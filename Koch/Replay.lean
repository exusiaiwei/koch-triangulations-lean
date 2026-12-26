module
public import Koch.Finish
public import Koch.Fast
public import Koch.Power
@[expose] public section
namespace Koch.Replay

/-- Leave 128 bits per lane. The checker verifies capacity at each step. -/
def B : ℕ := 2^128

/-- Unpack at most 32 coefficients at a time to keep intermediate integers small. -/
def chunk : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => (x &&& (B-1)) :: chunk n (x >>> 128)

def blocks : ℕ → ℕ → ℕ → List ℕ
  | 0, n, x => chunk n x
  | k+1, n, x => chunk 32 (x &&& (2^4096-1)) ++ blocks k (n-32) (x >>> 4096)

def unpack (n x : ℕ) := blocks (n/32) n x

def ordinary (a : List ℕ) := unpack (2*a.length-1) (packFast 7 B a ^ 2)

/-- Divide the identity in fusion_code by B-1 and remove the endpoint correction.
The subsequent call to quick validates this proposal without division. -/
def fus (d : ℕ) (a : List ℕ) :=
  let z := packFast 7 B a
  let g := autoPack B a.length (z * (B * packFast 7 B a.reverse))
  unpack (2*a.length-1) (((2*d*B*z^2 - 2*d*g) / (B-1)) - (d-1)*(g+z^2))

def scaled : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _, _, [] => []
  | k+1, r, x :: xs => (x >>> r) :: scaled k r xs

/-- Precision schedule. Entries give the two right shifts and prefix lengths.
The plan is untrusted. Each proposed reduction is checked by quick. -/
structure Plan where
  ru : ℕ
  rl : ℕ
  nu : ℕ
  nl : ℕ

def schedule : ℕ → Plan
  | 0 => ⟨1, 0, 3, 3⟩
  | 1 => ⟨1, 0, 5, 5⟩
  | 2 => ⟨1, 0, 9, 9⟩
  | 3 => ⟨1, 0, 17, 17⟩
  | 4 => ⟨1, 0, 33, 33⟩
  | 5 => ⟨46, 51, 53, 52⟩
  | 6 => ⟨57, 52, 80, 84⟩
  | 7 => ⟨56, 52, 128, 125⟩
  | 8 => ⟨58, 52, 190, 200⟩
  | 9 => ⟨57, 50, 307, 298⟩
  | 10 => ⟨58, 51, 458, 482⟩
  | 11 => ⟨58, 50, 744, 721⟩
  | 12 => ⟨58, 50, 1117, 1173⟩
  | 13 => ⟨59, 50, 1809, 1764⟩
  | 14 => ⟨60, 49, 2712, 2859⟩
  | 15 => ⟨59, 48, 4420, 4312⟩
  | 16 => ⟨60, 48, 6661, 7013⟩
  | 17 => ⟨62, 51, 5416, 5245⟩
  | 18 => ⟨61, 49, 4045, 4280⟩
  | 19 => ⟨60, 46, 3315, 3232⟩
  | 20 => ⟨61, 46, 2479, 2632⟩
  | 21 => ⟨60, 44, 2022, 1974⟩
  | 22 => ⟨59, 43, 1521, 1608⟩
  | 23 => ⟨59, 43, 1229, 1197⟩
  | 24 => ⟨57, 40, 920, 978⟩
  | 25 => ⟨57, 39, 748, 729⟩
  | 26 => ⟨55, 37, 562, 597⟩
  | 27 => ⟨56, 37, 455, 444⟩
  | 28 => ⟨54, 35, 341, 361⟩
  | 29 => ⟨53, 34, 278, 269⟩
  | 30 => ⟨52, 33, 208, 220⟩
  | 31 => ⟨52, 32, 169, 164⟩
  | 32 => ⟨51, 31, 126, 133⟩
  | 33 => ⟨51, 28, 101, 100⟩
  | 34 => ⟨51, 27, 76, 80⟩
  | 35 => ⟨49, 26, 62, 61⟩
  | 36 => ⟨49, 24, 46, 49⟩
  | 37 => ⟨49, 24, 38, 37⟩
  | 38 => ⟨48, 23, 28, 29⟩
  | 39 => ⟨46, 21, 23, 22⟩
  | 40 => ⟨46, 20, 17, 18⟩
  | 41 => ⟨46, 18, 14, 14⟩
  | 42 => ⟨44, 15, 11, 11⟩
  | 43 => ⟨45, 15, 9, 9⟩
  | 44 => ⟨44, 15, 7, 8⟩
  | 45 => ⟨46, 14, 6, 6⟩
  | _ => ⟨0,0,0,0⟩

/-- At each step only one of the two rows is needed along the chosen path.
The unused row gets the empty prefix, a valid lower approximation. -/
def step (odd : Bool) (s : ℕ) (t : State) : State × Bool :=
  let a := schedule s
  let b := decide (17 ≤ s)
  let yu := fus t.d t.l
  let yl := ordinary t.u
  let up := odd == decide (s % 2 = 1)
  let v : State := ⟨stride b t.d, 2*t.el + a.ru - (cost b+1), 2*t.eu + a.rl - cost b,
    scaled (if up then a.nu else 0) a.ru (shrink b yu),
    scaled (if up then 0 else a.nl) a.rl (shrink b yl)⟩
  (v, quick B t v b a.ru a.rl yu yl)

def half (odd : Bool) : ℕ → State × Bool
  | 0 => (init,true)
  | s+1 =>
    let t := half odd s
    let u := step odd s t.1
    (u.1,t.2 && u.2)

theorem half_ok (odd : Bool) (s : ℕ) (hc : (half odd s).2 = true) :
    Verified s (half odd s).1 := by
  induction s with
  | zero => exact initial
  | succ s ih =>
    rw [half] at hc ⊢
    have hs := Bool.and_eq_true _ _ |>.mp hc
    exact advance_fast (ih hs.1) hs.2

def terminal : State := ⟨536870912, 107811902346628, 116184773825913,
  [488,1946,2053,964,181,11], [182,2084,4079,2258,392,18]⟩

def checkU :=
  let t := half true 46
  t.2 && decide (t.1.d = terminal.d ∧ t.1.eu = terminal.eu ∧ t.1.u = terminal.u)

def checkL :=
  let t := half false 46
  t.2 && decide (t.1.d = terminal.d ∧ t.1.el = terminal.el ∧ t.1.l = terminal.l)

theorem assemble (hu : checkU = true) (hl : checkL = true) : Verified 46 terminal := by
  unfold checkU at hu
  unfold checkL at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu hl
  refine ⟨by decide, ?_, ?_⟩
  · rw [← hu.2.1, ← hu.2.2.1, ← hu.2.2.2]
    exact (half_ok true 46 hu.1).2.1
  · rw [← hl.2.1, ← hl.2.2.1, ← hl.2.2.2]
    exact (half_ok false 46 hl.1).2.2


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem upper_part : checkU = true := by decide +kernel
theorem lower_part : checkL = true := by decide +kernel

theorem certify : Verified 46 terminal := assemble upper_part lower_part

theorem compare :
    powerCheck 50860359 223996676172541 90830965892 (10^10) 46 = true := by
  decide +kernel

end Koch.Replay
