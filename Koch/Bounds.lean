module
public import Koch.Envelope
public import Koch.Bridge
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
Pass from count comparisons at Koch sizes to a lower bound for the
limsup over all vertex counts. Extended nonnegative reals allow this
step without assuming an a priori exponential upper bound.
-/
@[expose] public section
noncomputable section
namespace Koch
open Filter Topology
open scoped ENNReal

def growth : ℝ≥0∞ := limsup (fun n => ENNReal.ofReal (maxRoot n)) atTop

lemma koch_sizes : Tendsto (fun s : ℕ => 2^(s+1)+1) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro s
  exact (Nat.lt_two_pow_self (n:=s+1)).le.trans' (Nat.le_succ s) |>.trans (Nat.le_succ _)

lemma root_limit : Tendsto (fun s => rootCount (2^(s+1)+1) (Envelope.tri (s+1)))
    atTop (𝓝 Envelope.rate) := by
  simpa only [rootCount, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    Function.comp_def] using Envelope.tri_vertex_limit.comp (tendsto_add_atTop_nat 1)

lemma roots_le_max (h : ∀ s, Envelope.tri (s+1) ≤ trMax (2^(s+1)+1)) (s : ℕ) :
    rootCount (2^(s+1)+1) (Envelope.tri (s+1)) ≤ maxRoot (2^(s+1)+1) :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (h s))
    (div_nonneg zero_le_one (Nat.cast_nonneg _))

/-- The comparison in extended reals has no finiteness hypothesis. -/
theorem rate_le_growth (h : ∀ s, Envelope.tri (s+1) ≤ trMax (2^(s+1)+1)) :
    ENNReal.ofReal Envelope.rate ≤ growth := by
  unfold growth
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => le_top))
  intro B hB
  apply le_of_tendsto (ENNReal.tendsto_ofReal root_limit)
  exact (koch_sizes.eventually hB).mono fun s hs =>
    (ENNReal.ofReal_le_ofReal (roots_le_max h s)).trans hs

/-- The real-valued formulation needs the limsup to be finite. -/
theorem rate_le_C111 (hb : FiniteGrowth)
    (h : ∀ s, Envelope.tri (s+1) ≤ trMax (2^(s+1)+1)) : Envelope.rate ≤ C111 := by
  apply le_limsup_of_le hb.bounded
  intro B hB
  apply le_of_tendsto root_limit
  exact (koch_sizes.eventually hB).mono fun s hs => (roots_le_max h s).trans hs

lemma rate_nonneg : 0 ≤ Envelope.rate := (Real.exp_pos _).le

theorem lower_le_rate_pow (s : ℕ) :
    (Envelope.lower s : ℝ) ≤ Envelope.rate ^ (2^s : ℕ) := by
  have hr : rootCount (2^s) (Envelope.lower s) ≤ Envelope.rate := by
    simpa only [rootCount, Nat.cast_pow, Nat.cast_ofNat] using (Envelope.finite_bounds s).1
  have hn : (0:ℝ) ≤ rootCount (2^s) (Envelope.lower s) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := pow_le_pow_left₀ hn hr (2^s : ℕ)
  unfold rootCount at h
  rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (Nat.two_pow_pos s).ne'] at h
  exact h

theorem lower_le_C111_pow (s : ℕ) (hb : FiniteGrowth)
    (h : ∀ t, Envelope.tri (t+1) ≤ trMax (2^(t+1)+1)) :
    (Envelope.lower s : ℝ) ≤ C111 ^ (2^s : ℕ) :=
  (lower_le_rate_pow s).trans (pow_le_pow_left₀ rate_nonneg (rate_le_C111 hb h) _)

theorem lower_le_growth_pow (s : ℕ) (h : ∀ t, Envelope.tri (t+1) ≤ trMax (2^(t+1)+1)) :
    (Envelope.lower s : ℝ≥0∞) ≤ growth ^ (2^s : ℕ) := by
  have hh := ENNReal.ofReal_le_ofReal (lower_le_rate_pow s)
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_pow rate_nonneg] at hh
  exact hh.trans (pow_le_pow_left' (rate_le_growth h) _)

end Koch
