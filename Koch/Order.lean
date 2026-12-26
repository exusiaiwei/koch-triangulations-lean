module
public import Koch.Fusion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring

/-!
Comparison of profiles by increasing concave tests. The extra condition at
the origin controls the point where a fusion interval starts translating.
Grid restriction uses only the ordinary concavity part of the hypothesis.
-/
@[expose] public section
namespace Koch
open Finset

def Nice (f : Test) : Prop :=
  Monotone f ∧ ∀ i, f i + f (i+2) ≤ 2*f (i+1)

def Admissible (f : Test) : Prop := Nice f ∧ f 1 ≤ 3*f 0

variable {f : Test}

lemma Nice.slope (hf : Nice f) {i j : ℕ} (h : i ≤ j) :
    f i + f (j+1) ≤ f (i+1) + f j := by
  induction h with
  | refl => omega
  | @step j h ih =>
    change f i + f (j+2) ≤ f (i+1) + f (j+1)
    have := hf.2 j
    omega

lemma Nice.increments (hf : Nice f) {i j : ℕ} (h : i ≤ j) (d : ℕ) :
    f i + f (j+d) ≤ f (i+d) + f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    change f i + f (j+d+1) ≤ f (i+d+1) + f j
    have := hf.slope (Nat.add_le_add_right h d)
    omega

lemma nice_stride (hf : Nice f) (d : ℕ) : Nice (fun i => f (d*i)) := by
  constructor
  · intro i j h
    exact hf.1 (Nat.mul_le_mul_left d h)
  · intro i
    have := hf.increments (Nat.le_add_right (d*i) d) d
    dsimp only
    rw [show d*(i+2)=d*i+d+d by ring, show d*(i+1)=d*i+d by ring]
    omega

lemma nice_plus_left (hf : Admissible f) (j : ℕ) :
    Admissible (fun i => plus i j f) := by
  unfold plus
  refine ⟨⟨fun _ _ h => hf.1.1 (Nat.add_le_add_right h j), ?_⟩, ?_⟩
  · intro i
    simpa only [Nat.add_right_comm i 2 j, Nat.add_right_comm i 1 j] using hf.1.2 (i+j)
  · have := hf.1.slope (Nat.zero_le j)
    rw [zero_add] at this
    have h := hf.1.1 (Nat.zero_le j)
    have h0 := hf.2
    dsimp only
    rw [zero_add, add_comm 1 j]
    omega

lemma nice_plus_right (hf : Admissible f) (i : ℕ) :
    Admissible (fun j => plus i j f) := by
  simpa only [plus, add_comm i] using nice_plus_left hf i

lemma fusion_swap (i j : ℕ) : fusion i j f = fusion j i f := by
  unfold fusion gap
  rw [min_comm, add_comm (i-j)]

lemma fusion_grow (f : Test) {i j : ℕ} (h : i < j) :
    fusion (i+1) j f = fusion i j f + f (j-i-1) + f (i+j+1) := by
  unfold fusion gap
  rw [show 2*min (i+1) j+1 = (2*min i j+1)+1+1 by omega, sum_range_succ,
    sum_range_succ', show i+1-j+(j-(i+1))+(2*min i j+1+1)=i+j+1 by omega]
  simp only [add_zero, show i+1-j+(j-(i+1))=j-i-1 by omega,
    show ∀ x, j-i-1+(x+1)=i-j+(j-i)+x by intro x; omega]

lemma fusion_slide (f : Test) {i j : ℕ} (h : j ≤ i) :
    fusion (i+1) j f + f (i-j) = fusion i j f + f (i+j+1) := by
  unfold fusion gap
  rw [min_eq_right h, min_eq_right (by omega : j ≤ i+1),
    show i+1-j+(j-(i+1))=i-j+1 by omega,
    show i-j+(j-i)=i-j by omega]
  have hs := sum_range_succ' (fun k => f (i-j+k)) (2*j+1)
  rw [sum_range_succ] at hs
  rw [show i-j+(2*j+1)=i+j+1 by omega] at hs
  simpa only [add_zero, Nat.add_left_comm (i-j) 1, Nat.add_comm _ 1, ← Nat.add_assoc] using hs.symm

lemma nice_fusion_left (hf : Admissible f) (j : ℕ) :
    Admissible (fun i => fusion i j f) := by
  refine ⟨⟨monotone_nat_of_le_succ ?_, ?_⟩, ?_⟩
  · intro i
    by_cases h : i < j
    · rw [fusion_grow f h]
      omega
    · have h1 := fusion_slide f (by omega : j ≤ i)
      have := hf.1.1 (by omega : i-j ≤ i+j+1)
      omega
  · intro i
    change fusion i j f + fusion (i+1+1) j f ≤ 2*fusion (i+1) j f
    by_cases h : i+1 < j
    · have h0 := fusion_grow f (by omega : i < j)
      have h1 := fusion_grow f h
      have hh := hf.1.slope (by omega : j-(i+1)-1 ≤ i+j+1)
      rw [show j-(i+1)-1+1 = j-i-1 by omega, show i+j+1+1=i+1+j+1 by omega] at hh
      omega
    · by_cases h' : j ≤ i
      · have h0 := fusion_slide f h'
        have h1 := fusion_slide f (by omega : j ≤ i+1)
        have hh := hf.1.slope (by omega : i-j ≤ i+j+1)
        rw [show i-j+1=i+1-j by omega, show i+j+1+1=i+1+j+1 by omega] at hh
        omega
      · have h0 := fusion_grow f (by omega : i < j)
        have h1 := fusion_slide f (by omega : j ≤ i+1)
        have hh := hf.1.slope (Nat.zero_le (i+j+1))
        rw [zero_add, show i+j+1+1=i+1+j+1 by omega] at hh
        rw [show j-i-1=0 by omega] at h0
        rw [show i+1-j=0 by omega] at h1
        have := hf.2
        omega
  · cases j with
    | zero => simpa [fusion, gap] using hf.2
    | succ j =>
      have hh := hf.1.2 j
      dsimp only
      rw [fusion_grow f (Nat.succ_pos j)]
      simp only [show fusion 0 (j+1) f=f (j+1) by simp [fusion,gap],
        Nat.sub_zero, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.zero_add]
      rw [show j+1+1=j+2 by omega]
      omega

lemma nice_fusion_right (hf : Admissible f) (i : ℕ) :
    Admissible (fun j => fusion i j f) := by
  simpa only [fusion_swap (f:=f) i] using nice_fusion_left hf i

/-- Pair opposite sites of one interval. A concave test integrates
to at least the trapezoid determined by its two end values. -/
lemma trapezoid_one (hf : Nice f) (a d : ℕ) :
    (d+1)*(f a + f (a+d)) ≤ 2 * ∑ k ∈ range (d+1), f (a+k) := by
  have h : ∑ _k ∈ range (d+1), (f a + f (a+d)) ≤
      ∑ k ∈ range (d+1), (f (a+k) + f (a+(d-k))) := by
    refine sum_le_sum ?_
    intro k hk
    have hk' : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
    have h := hf.increments (Nat.le_add_right a k) (d-k)
    rw [show a+k+(d-k)=a+d by omega, add_comm (f (a+(d-k)))] at h
    exact h
  have hr := sum_range_reflect (fun k => f (a+k)) (d+1)
  simp only [Nat.add_sub_cancel] at hr
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, card_range, sum_add_distrib, hr, two_mul] using h

lemma trapezoid_strip (hf : Nice f) (a d n : ℕ) :
    2*d*(∑ i ∈ range (n+1), f (a+d*i)) + f a + f (a+d*n) ≤
      2*(∑ r ∈ range (d*n+1), f (a+r)) + d*(f a + f (a+d*n)) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, add_zero, sum_range_succ, range_zero, sum_empty, zero_add]
    exact le_of_eq (by ring)
  | succ n ih =>
    have h := trapezoid_one hf (a+d*n) d
    have hh : (∑ r ∈ range (d*n+d+1), f (a+r)) + f (a+d*n) =
        (∑ r ∈ range (d*n+1), f (a+r)) + ∑ r ∈ range (d+1), f (a+d*n+r) := by
      rw [Nat.add_assoc (d*n) d 1, sum_range_add, sum_range_succ (fun r => f (a+r)) (d*n)]
      simp only [← Nat.add_assoc]
      ac_rfl
    rw [sum_range_succ (fun i => f (a+d*i)) (n+1), Nat.mul_succ, ← Nat.add_assoc a (d*n)]
    simp only [Nat.add_mul, Nat.mul_add, one_mul, Nat.mul_assoc] at h ih ⊢
    omega

/-- Compare the two grids in the interval product. No lower bound on
the size of either input is required. -/
lemma trapezoid (hf : Nice f) (d i j : ℕ) (hd : 0 < d) :
    2*d*fusion i j (fun k => f (d*k)) ≤
      2*fusion (d*i) (d*j) f + (d-1)*(f (d*(gap i j)) + f (d*(i+j))) := by
  have hgap : gap (d*i) (d*j) = d*gap i j := by
    unfold gap
    rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  have hmin : 2*min (d*i) (d*j) = d*(2*min i j) := by
    rcases Nat.le_total i j with hij | hij
    · rw [min_eq_left hij, min_eq_left (Nat.mul_le_mul_left d hij)]
      ring
    · rw [min_eq_right hij, min_eq_right (Nat.mul_le_mul_left d hij)]
      ring
  have h := trapezoid_strip hf (d*gap i j) d (2*min i j)
  have he : d*gap i j + d*(2*min i j) = d*(i+j) := by
    rw [← Nat.mul_add]
    unfold gap
    congr 1
    omega
  rw [he] at h
  have heq : d*(f (d*gap i j)+f (d*(i+j))) =
      (d-1)*(f (d*gap i j)+f (d*(i+j))) + (f (d*gap i j)+f (d*(i+j))) := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  rw [heq] at h
  unfold fusion
  rw [hgap, hmin]
  simp only [Nat.mul_add d (gap i j)]
  omega

end Koch
