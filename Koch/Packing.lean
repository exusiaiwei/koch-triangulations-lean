module
public import Koch.Profiles
import Mathlib.Tactic.Ring

/-! Exact single-evaluation identities for bounded nonnegative profiles. -/
@[expose] public section
namespace Koch

variable {p q : Profile} {n B : ℕ}

def Cuts (p : Profile) (n : ℕ) : Prop :=
  ∀ f g : Test, (∀ i, i < n → f i = g i) → p f = p g

def pop (p : Profile) (f : Test) := p (fun | 0 => 0 | i+1 => f i)
def unit0 : Test := fun | 0 => 1 | _+1 => 0
def radix (B : ℕ) : Test := fun i => B^i

lemma Lin.pop (h : Lin p) : Lin (Koch.pop p) := by
  intro f g
  unfold Koch.pop
  rw [← h]
  congr 1
  funext i
  cases i <;> rfl

lemma Cuts.pop (h : Cuts p (n+1)) : Cuts (Koch.pop p) n := by
  intro f g hfg
  apply h
  rintro (_|i) hi
  · rfl
  · exact hfg i (by omega)

lemma split (h : Lin p) (f : Test) :
    p f = f 0 * p unit0 + pop p (fun i => f (i+1)) := by
  unfold pop
  rw [← h.scale, ← h]
  congr 1
  funext i
  cases i <;> simp [unit0]

lemma radix_split (h : Lin p) (B : ℕ) :
    p (radix B) = p unit0 + B * pop p (radix B) := by
  rw [split h, ← h.pop.scale]
  simp [radix, pow_succ', mul_comm]

lemma pack_injective (hp : Lin p) (hq : Lin q) (cp : Cuts p n) (cq : Cuts q n)
    (bp : p one < B) (bq : q one < B) (e : p (radix B) = q (radix B)) : p = q := by
  induction n generalizing p q with
  | zero =>
    funext f
    rw [cp f (fun _ => 0) (by omega), cq f (fun _ => 0) (by omega), hp.zero, hq.zero]
  | succ n ih =>
    rw [radix_split hp, radix_split hq] at e
    rw [split hp one] at bp
    rw [split hq one] at bq
    unfold one at bp bq
    simp only [one_mul] at bp bq
    have hh := congrArg (· % B) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show p unit0 < B by omega),
      Nat.mod_eq_of_lt (show q unit0 < B by omega)] at hh
    rw [hh] at e
    have he := Nat.eq_of_mul_eq_mul_left (show 0 < B by omega) (Nat.add_left_cancel e)
    have ht := ih hp.pop hq.pop cp.pop cq.pop (by unfold one; omega)
      (by unfold one; omega) he
    funext f
    rw [split hp, split hq, hh, ht]

/-- A list of nonnegative weights in increasing index order. -/
def act : List ℕ → Profile
  | [], _ => 0
  | x :: xs, f => x * f 0 + act xs (fun i => f (i+1))

lemma act_lin (a : List ℕ) : Lin (act a) := by
  induction a with
  | nil => intro f g; rfl
  | cons x xs ih =>
    intro f g
    simp only [act, mul_add, ih (fun i => f (i+1)) (fun i => g (i+1))]
    ac_rfl

lemma act_cut (a : List ℕ) : Cuts (act a) a.length := by
  induction a with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro f g h
    rw [List.length_cons] at h
    rw [act, act, h 0 (by omega), ih _ (fun i => g (i+1)) (fun i hi => h (i+1) (by omega))]

lemma act_const (a : List ℕ) (x : ℕ) : act a (fun _ => x) = x * act a one := by
  simpa only [one, mul_one] using (act_lin a).scale x one

lemma act_swap (a : List ℕ) (h : Lin p) (F : ℕ → Test) :
    act a (fun i => p (F i)) = p (fun j => act a (fun i => F i j)) := by
  induction a generalizing F with
  | nil => exact h.zero.symm
  | cons x xs ih =>
    simp only [act]
    rw [ih (fun i => F (i+1)), h _ _, h.scale]

def sq (a : List ℕ) (F : ℕ → Test) := act a (fun i => act a (F i))

variable (a : List ℕ)
lemma sq_add (F G : ℕ → Test) :
    sq a (fun i j => F i j + G i j) = sq a F + sq a G := by
  simp only [sq, act_lin a _ _]

lemma sq_scale (k : ℕ) (F : ℕ → Test) :
    sq a (fun i j => k * F i j) = k * sq a F := by
  simp only [sq, (act_lin a).scale]

lemma sq_sep (f g : Test) :
    sq a (fun i j => f i * g j) = act a f * act a g := by
  unfold sq
  simp only [(act_lin a).scale]
  rw [mul_comm, ← (act_lin a).scale]
  congr 1
  funext i
  rw [mul_comm]

lemma sq_swap (F : ℕ → Test) :
    sq a (fun i j => F j i) = sq a F := by
  exact (act_swap a (act_lin a) F).symm

lemma sq_congr {F G : ℕ → Test} (h : ∀ i j, i < a.length → j < a.length → F i j = G i j) :
    sq a F = sq a G := by
  apply act_cut
  intro i hi
  apply act_cut
  exact fun j hj => h i j hi hj

lemma sq_const (k : ℕ) : sq a (fun _ _ => k) = k * (act a one)^2 := by
  simp only [sq, act_const, pow_two, mul_assoc]

lemma sq_bound (F : ℕ → Test) (k : ℕ) (h : ∀ i j, i < a.length → j < a.length → F i j ≤ k) :
    sq a F ≤ k * (act a one)^2 := by
  rw [← sq_const, sq_congr a (F := F) (G := fun i j => min (F i j) k)
    (fun i j hi hj => (min_eq_left (h i j hi hj)).symm)]
  exact (act_lin a).mono fun _ => (act_lin a).mono fun _ => min_le_right _ _

lemma sq_pow (B : ℕ) :
    sq a (fun i j => B^(i+j)) = (act a (radix B))^2 := by
  simp only [pow_add, pow_two, sq_sep]
  rfl

/-- Discard everything below lane n in a product. The remainder is bounded
by the square of the mass times the place value of the previous lane. -/
lemma upper_lanes (B n : ℕ) (hB : 0 < B) (hb : (act a one)^2 < B)
    (F : ℕ → Test) :
    sq a (fun i j => B^(F i j)) / B^n =
      sq a (fun i j => if n ≤ F i j then B^(F i j - n) else 0) := by
  cases n with
  | zero => simp
  | succ n =>
    let L := fun i j => if n+1 ≤ F i j then 0 else B^(F i j)
    let H := fun i j => if n+1 ≤ F i j then B^(F i j - (n+1)) else 0
    have eq : sq a (fun i j => B^(F i j)) = sq a L + B^(n+1) * sq a H := by
      rw [← sq_scale, ← sq_add]
      apply sq_congr
      intro i j _ _
      unfold L H
      split
      · next h => rw [zero_add, ← pow_add, Nat.add_sub_of_le h]
      · simp
    have hL : sq a L ≤ B^n * (act a one)^2 := by
      apply sq_bound
      intro i j _ _
      unfold L
      split
      · exact Nat.zero_le _
      · exact Nat.pow_le_pow_right hB (by omega)
    have lt : sq a L < B^(n+1) := by
      rw [pow_succ]
      exact hL.trans_lt (Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos hB))
    rw [eq, Nat.add_mul_div_left _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt lt, zero_add]

def revRadix (B n : ℕ) : Test := fun j => B^(n-j)
def autoPack (B n x : ℕ) := x / B^n + B * (x / B^(n+1))

/-- The gap polynomial comes from the two upper halves of an autocorrelation. -/
lemma gap_pow (B : ℕ) (hB : 0 < B) (hb : (act a one)^2 < B) :
    sq a (fun i j => B^(gap i j)) =
    autoPack B a.length (act a (radix B) * act a (revRadix B a.length)) := by
  let n := a.length
  let F := fun i j => i + (n-j)
  have he : act a (radix B) * act a (revRadix B n) = sq a (fun i j => B^(F i j)) := by
    simp only [F, pow_add, sq_sep]
    rfl
  unfold autoPack
  rw [he, upper_lanes a B n hB hb F, upper_lanes a B (n+1) hB hb F,
    ← sq_scale, ← sq_swap a (fun i j => B * (if n+1 ≤ F i j then B^(F i j - (n+1)) else 0)),
    ← sq_add]
  apply sq_congr
  intro i j hi hj
  change i < n at hi
  change j < n at hj
  unfold F gap
  split
  · rw [ite_eq_right (by omega), mul_zero, add_zero]
    congr 1
    omega
  · rw [ite_eq_left (by omega), zero_add, ← pow_succ']
    congr 1
    omega

end Koch
