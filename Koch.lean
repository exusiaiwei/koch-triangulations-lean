module
public import Koch.Amplify
public import Koch.Replay

/-!
Growth of the maximum number of triangulations of planar point sets.
There are no hypotheses on the main extended-real or integer statements.
-/
@[expose] public section
namespace Koch
open Filter
open scoped ENNReal

theorem certified_rate : (90830965892 : ℝ) / 10000000000 < Envelope.rate := by
  have hw : (50860359:ℝ) * 2^223996676172541 ≤ (Envelope.lower 46 : ℝ) := by
    exact_mod_cast (finish_mass (m := 50860359) (e := 223996676172541)
      Replay.certify (by decide +kernel))
  have h := power_lower_bound (by decide) rate_nonneg
    (hw.trans (lower_le_rate_pow 46)) Replay.compare
  norm_num at h ⊢
  exact h

/-- Problem 111a. The limsup is taken in the extended nonnegative reals. -/
theorem c111_lower : (90830965892 : ℝ≥0∞) / 10000000000 < growth := by
  have h := ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _ : 0 < Envelope.rate) |>.mpr certified_rate
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h
  exact h.trans_le construct_growth

/-- Equivalent lower-bound formulation when working in the real numbers. -/
theorem c111_real (hb : FiniteGrowth) : (90830965892 : ℝ) / 10000000000 < C111 :=
  certified_rate.trans_le (rate_le_C111 hb tri_le_max)

/-- No limits or real-number inequalities in the triangulation count itself. -/
theorem many_triangulations :
    ∀ᶠ s in atTop, ∃ P : Configuration (2^(s+1)+1), GeneralPosition P ∧
      90830965892^(2^(s+1)+1) < 10000000000^(2^(s+1)+1) * tr P :=
  eventual_points (by decide) (by push_cast; exact certified_rate)

/-- The supermultiplicative argument fills in every sufficiently large size. -/
theorem all_large_sizes :
    ∀ᶠ n in atTop, ∃ P : Configuration n, GeneralPosition P ∧
      90830965892^n < 10000000000^n * tr P :=
  eventual_all (by decide) (by push_cast; exact certified_rate)

end Koch
