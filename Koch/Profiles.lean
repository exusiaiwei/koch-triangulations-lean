module
public import Koch.Fusion
import Mathlib.Tactic.Ring

@[expose] public section
namespace Koch
open Finset

def Lin (p : Profile) : Prop :=
  ∀ f g : Test, p (fun i => f i + g i) = p f + p g

variable {p q : Profile}

lemma Lin.zero (h : Lin p) : p (fun _ => 0) = 0 := by
  have := h (fun _ => 0) (fun _ => 0)
  simp only [Nat.add_zero] at this
  omega

lemma Lin.scale (h : Lin p) (a : ℕ) (f : Test) :
    p (fun i => a * f i) = a * p f := by
  induction a with
  | zero => simp [h.zero]
  | succ a ih =>
    simp only [Nat.succ_mul]
    rw [h _ f, ih]

lemma Lin.mono (h : Lin p) {f g : Test} (hfg : ∀ i, f i ≤ g i) : p f ≤ p g := by
  have he : g = fun i => f i + (g i - f i) := funext fun i =>
    (Nat.add_sub_of_le (hfg i)).symm
  exact (Nat.le_add_right (p f) (p (fun i => g i - f i))).trans_eq
    ((h f _).symm.trans (congrArg p he.symm))

lemma Lin.bi (hp : Lin p) (hq : Lin q) {K : ℕ → ℕ → Profile}
    (hk : ∀ i j, Lin (K i j)) : Lin (join K p q) := by
  intro f g
  unfold join
  simp only [hk _ _ f g, hq _ _, hp _ _]

lemma fusion_lin (i j : ℕ) : Lin (fusion i j) := by
  intro f g
  simp only [fusion, sum_add_distrib]

lemma plus_lin (i j : ℕ) : Lin (plus i j) := fun _ _ => rfl

lemma Lin.interchange (hp : Lin p) (a : ℕ) (F : ℕ → Test) :
    p (fun b => shift a (F b)) = shift a (fun i => p (fun b => F b i)) := by
  induction a generalizing F with
  | zero => rfl
  | succ a ih =>
    simp only [shift_succ, hp _ _]
    rw [ih, ih (fun b i => F b (i+1))]

def change (p : Profile) : Profile := fun f => p (fun i => shift i f)

theorem change_join {K H : ℕ → ℕ → Profile}
    (map : ∀ a b f, K a b (fun k => shift k f) = join H (shift a) (shift b) f)
    (hq : Lin (change q)) :
    change (join K p q) = join H (change p) (change q) := by
  funext f
  change p (fun a => q (fun b => K a b (fun k => shift k f))) =
    p (fun a => shift a (fun i => change q (fun j => H i j f)))
  congr 1
  funext a
  simp only [map, join]
  rw [← hq.interchange a (fun j i => H i j f)]
  unfold change
  congr 1
  funext b
  exact (Lin.interchange (show Lin (shift b) from shift_add b) a (fun j i => H i j f)).symm

/-- Raw RW profiles indexed by the number of visible edges. The second
component is the first component for the reflected chain. -/
def raw : ℕ → Profile × Profile
  | 0 => (fun f => f 1, fun f => f 1)
  | s+1 => (join convex (raw s).2 (raw s).2, join plus (raw s).1 (raw s).1)

def seed (f : Test) := f 0 + f 1

def koch : ℕ → Profile × Profile
  | 0 => (seed, seed)
  | s+1 => (join fusion (koch s).2 (koch s).2, join plus (koch s).1 (koch s).1)

lemma koch_lin (s : ℕ) : Lin (koch s).1 ∧ Lin (koch s).2 := by
  induction s with
  | zero =>
    have h : Lin seed := by intro f g; simp only [seed]; ac_rfl
    exact ⟨h, h⟩
  | succ s ih => exact ⟨ih.2.bi ih.2 fusion_lin, ih.1.bi ih.1 plus_lin⟩

theorem koch_change (s : ℕ) :
    change (raw s).1 = (koch s).1 ∧ change (raw s).2 = (koch s).2 := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have hl := koch_lin s
    rw [← ih.1, ← ih.2] at hl
    have hm : ∀ a b f, plus a b (fun k => shift k f) =
        join plus (shift a) (shift b) f := fun a b f => (shift_sum a b f).symm
    simp only [raw, koch, change_join fusion_identity hl.2, change_join hm hl.1, ih.1, ih.2,
      and_self]

def one : Test := fun _ => 1
def dim : Test := fun i => 2*i+1

lemma shift_one (k : ℕ) : shift k one = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [shift_succ, pow_succ]
    unfold one at *
    omega

lemma shift_dim (k : ℕ) : shift k dim = 2^k * (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : Lin (shift k) := shift_add k
    rw [shift_succ, show (fun i => dim (i+1)) = (fun i => dim i + 2 * one i) by
        funext i; unfold dim one; omega, shift_add, hl.scale, shift_one, ih, pow_succ]
    ring

/-- Product whose (2^s)-th root is the twin-chain growth constant. -/
def twin (s : ℕ) : ℕ :=
  (raw s).1 (fun k => 2^k) * (raw s).2 (fun k => 2^k * (k+1))

theorem twin_eval (s : ℕ) : twin s = (koch s).1 one * (koch s).2 dim := by
  rw [← (koch_change s).1, ← (koch_change s).2]
  simp only [change, shift_one, shift_dim, twin]

end Koch
