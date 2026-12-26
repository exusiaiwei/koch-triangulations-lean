module
public import Koch.Packing
import Mathlib.Tactic.Ring

/-!
Product witnesses. A single carry-free evaluation verifies a whole list at
once. Coefficients need not be computed by a quadratic double sum in Lean.
-/
@[expose] public section
namespace Koch
open Finset

def encode (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * encode B xs

def backward (B : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | n, x :: xs => x * B^n + backward B (n-1) xs

lemma encode_eq (B : ℕ) (a : List ℕ) : encode B a = act a (radix B) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [encode, ih, act, ← (act_lin xs).scale]
    simp [radix, pow_succ']

lemma mass_eq (a : List ℕ) : encode 1 a = act a one := by
  rw [encode_eq, show radix 1 = one by funext i; simp [radix, one]]

lemma back_eq (B n : ℕ) (a : List ℕ) : backward B n a = act a (revRadix B n) := by
  induction a generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [backward, ih, act]
    unfold revRadix
    rw [show (fun i => B^(n-1-i)) = (fun i => B^(n-(i+1))) by
      funext i; rw [Nat.sub_sub, add_comm 1]]
    rfl

/-- Twice the trapezoid weights on the grid, encoded as an additive
identity. Keeping the endpoint correction on the right avoids subtraction. -/
def whole (a : List ℕ) (d : ℕ) (f : Test) :=
  2*d * sq a (fun i j => fusion i j f)

def ends (a y : List ℕ) (d : ℕ) (f : Test) :=
  act y f + (d-1) * (sq a (fun i j => f (gap i j)) + sq a (fun i j => f (i+j)))

variable (a y : List ℕ) (d B : ℕ)

lemma whole_lin : Lin (whole a d) := by
  intro f g
  simp only [whole, fusion_lin _ _ f g, sq_add, mul_add]

lemma ends_lin : Lin (ends a y d) := by
  intro f g
  simp only [ends, act_lin y f g, sq_add, mul_add]
  ac_rfl

lemma whole_cut : Cuts (whole a d) (2*a.length+1+y.length) := by
  intro f g h
  unfold whole
  congr 1
  apply sq_congr
  intro i j hi hj
  apply sum_congr rfl
  intro k hk
  apply h
  simp only [mem_range] at hk
  unfold gap
  omega

lemma ends_cut : Cuts (ends a y d) (2*a.length+1+y.length) := by
  intro f g h
  unfold ends
  rw [act_cut y f g (fun i hi => h i (by omega))]
  congr 2
  · apply congrArg₂ (· + ·)
    · apply sq_congr
      intro i j hi hj
      apply h
      unfold gap
      omega
    · apply sq_congr
      intro i j hi hj
      apply h
      omega

lemma whole_bound :
    whole a d one ≤ 2*d*((2*a.length+1)*(act a one)^2) := by
  apply Nat.mul_le_mul_left
  apply sq_bound
  intro i j hi hj
  simp [fusion, one]
  omega

lemma ends_mass :
    ends a y d one = act y one + (d-1) * ((act a one)^2 + (act a one)^2) := by
  unfold ends
  simp only [one, sq_const, one_mul]

lemma geom (hB : 0 < B) (k m : ℕ) :
    (B-1) * (∑ t ∈ range m, B^(k+t)) + B^k = B^(k+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih, ← one_add_mul,
      show 1+(B-1) = B by omega, ← pow_succ']
    rfl

lemma fusion_code (hB : 0 < B) :
    (B-1) * whole a d (radix B) + 2*d*sq a (fun i j => B^(gap i j)) =
      2*d*B*(act a (radix B))^2 := by
  rw [whole, mul_left_comm, ← mul_add, mul_assoc (2*d), ← sq_pow, ← sq_scale, ← sq_add,
    ← sq_scale a B]
  congr 1
  apply sq_congr
  intro i j _ _
  rw [fusion, show radix B = (fun i => B^i) by rfl, geom B hB,
    show gap i j + (2*min i j+1) = i+j+1 by unfold gap; omega, pow_succ']

/-- The witness y for a convex join is doubled, including for d = 1. -/
def checkFusion (B d : ℕ) (a y : List ℕ) : Bool :=
  let v := (encode 1 a)^2
  let z := encode B a
  let g := autoPack B a.length (z * backward B a.length a)
  decide (1 < B ∧ v < B ∧ 2*d*((2*a.length+1)*v) < B ∧
    encode 1 y + (d-1)*(v+v) < B ∧
    (B-1)*(encode B y + (d-1)*(g+z^2)) + 2*d*g = 2*d*B*z^2)

def checkPlus (B : ℕ) (a y : List ℕ) : Bool :=
  decide ((encode 1 a)^2 < B ∧ encode 1 y < B ∧ (encode B a)^2 = encode B y)

theorem checkFusion_spec (h : checkFusion B d a y = true) : whole a d = ends a y d := by
  simp only [checkFusion, decide_eq_true_eq, encode_eq, show radix 1 = one by funext i; simp [radix, one], back_eq] at h
  obtain ⟨hb, hv, hl, hr, h⟩ := h
  apply pack_injective (B := B) (whole_lin a d) (ends_lin a y d) (whole_cut a y d)
    (ends_cut a y d) ((whole_bound a d).trans_lt hl) (by rw [ends_mass]; exact hr)
  rw [← gap_pow a B (by omega) hv] at h
  have he := (fusion_code a d B (by omega)).trans h.symm
  have hh := Nat.eq_of_mul_eq_mul_left (show 0 < B-1 by omega) (Nat.add_right_cancel he)
  rw [ends, show (fun i j => radix B (i+j)) = (fun i j => B^(i+j)) by rfl, sq_pow]
  exact hh

theorem checkPlus_spec (h : checkPlus B a y = true) (f : Test) :
    act y f = sq a (fun i j => f (i+j)) := by
  simp only [checkPlus, decide_eq_true_eq, encode_eq, show radix 1 = one by funext i; simp [radix, one]] at h
  obtain ⟨hl, hr, he⟩ := h
  let p : Profile := fun g => sq a (fun i j => g (i+j))
  have hp : Lin p := fun f g => sq_add a (fun i j => f (i+j)) (fun i j => g (i+j))
  have cp : Cuts p (2*a.length+y.length) := by
    intro u v huv
    exact sq_congr a (fun i j hi hj => huv (i+j) (by omega))
  have cy : Cuts (act y) (2*a.length+y.length) := by
    intro u v huv
    exact act_cut y u v fun i hi => huv i (by omega)
  have bp : p one < B := by simpa only [p, one, sq_const, one_mul] using hl
  have eq := pack_injective hp (act_lin y) cp cy bp hr ((sq_pow a B).trans he)
  exact congrArg (fun q => q f) eq.symm

end Koch
