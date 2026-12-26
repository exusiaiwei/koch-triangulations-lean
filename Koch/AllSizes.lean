module
public import Koch.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Amplify one strictly better finite block by supermultiplicativity.
The bounded number of leftover vertices costs a fixed factor, which is
absorbed by the strict gain per block. No growth upper bound is needed.
-/
@[expose] public section
namespace Koch
open Filter Topology

/-- Concatenating k blocks and a remainder. -/
lemma blocks_le_trMax (hmul : ∀ m n, trMax m * trMax n ≤ trMax (m+n))
    (hpos : ∀ n, 0 < trMax n) (m k r : ℕ) :
    trMax m ^ k ≤ trMax (m*k+r) := by
  induction k with
  | zero => rw [pow_zero, Nat.mul_zero, zero_add]; exact hpos r
  | succ k ih =>
    rw [pow_succ', Nat.mul_succ, Nat.add_comm (m*k) m, Nat.add_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (hmul m (m*k+r))

/-- If one block beats a nonnegative real base x, then all sufficiently
large sizes beat the same base. This includes x = 0. -/
theorem amplify_block (hmul : ∀ m n, trMax m * trMax n ≤ trMax (m+n))
    (hpos : ∀ n, 0 < trMax n) {x : ℝ} (hx : 0 ≤ x)
    {m : ℕ} (hm : 0 < m) (h : x^m < (trMax m:ℝ)) :
    ∀ᶠ n in atTop, x^n < (trMax n:ℝ) := by
  have hm' : (0:ℝ) < trMax m := Nat.cast_pos.mpr (hpos m)
  have hc := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (pow_nonneg hx m) hm'.le) ((div_lt_one hm').mpr h)).mul_const ((1+x)^m)
  rw [zero_mul] at hc
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds zero_lt_one))
  refine eventually_atTop.2 ⟨K*m, fun n hn => ?_⟩
  let k := n/m
  let r := n%m
  have hk : K ≤ k := (Nat.le_div_iff_mul_le hm).mpr hn
  have hr : r ≤ m := (Nat.mod_lt n hm).le
  have he : m*k+r=n := Nat.div_add_mod n m
  have hs : (x^m/(trMax m:ℝ))^k * (1+x)^m < 1 := hK k hk
  rw [div_pow, div_mul_eq_mul_div, div_lt_one (pow_pos hm' k)] at hs
  have hr' : x^r ≤ (1+x)^m :=
    (pow_le_pow_left₀ hx (by linarith : x ≤ 1+x) r).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) hr)
  calc
    x^n = (x^m)^k * x^r := by rw [← pow_mul, ← pow_add, he]
    _ ≤ (x^m)^k * (1+x)^m := mul_le_mul_of_nonneg_left hr' (by positivity)
    _ < (trMax m:ℝ)^k := hs
    _ ≤ (trMax n:ℝ) := by
      have hh := blocks_le_trMax hmul hpos m k r
      rw [he] at hh
      exact_mod_cast hh

/-- A point configuration beats any strict rational lower bound on
the Koch rate at every sufficiently large vertex count. -/
theorem all_sizes (hmul : ∀ m n, trMax m * trMax n ≤ trMax (m+n))
    (hpos : ∀ n, 0 < trMax n)
    (htri : ∀ s, Envelope.tri (s+1) ≤ trMax (2^(s+1)+1))
    {q d : ℕ} (hd : 0 < d) (h : (q:ℝ)/d < Envelope.rate) :
    ∀ᶠ n in atTop, ∃ P : Configuration n, GeneralPosition P ∧ q^n < d^n * tr P := by
  obtain ⟨s,hs⟩ := (root_limit.eventually (lt_mem_nhds h)).exists
  let m := 2^(s+1)+1
  have hm : 0 < m := Nat.succ_pos _
  have hx : (0:ℝ) ≤ (q:ℝ)/d := by positivity
  have hb : (q:ℝ)/d < maxRoot m := lt_of_lt_of_le hs (roots_le_max htri s)
  have hp := pow_lt_pow_left₀ hb hx hm.ne'
  unfold maxRoot rootCount at hp
  rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm.ne'] at hp
  refine (amplify_block hmul hpos hx hm hp).mono ?_
  intro n hn
  obtain ⟨P,hP,htr⟩ := trMax_mem n
  refine ⟨P,hP,?_⟩
  rw [div_pow, div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hd) n), mul_comm] at hn
  rw [htr]
  exact_mod_cast hn

end Koch
