module
public import Koch.Combine
public import Koch.Geometry
public import Koch.Maximal
public import Koch.Counts
public import Koch.Bounds

/-! No asymptotic or geometric input is assumed. The two forests for the
lower half give one upper tree from each of the two reflected children. -/
@[expose] public section
namespace Koch
open Filter Topology
open scoped ENNReal

theorem construct (s : ℕ) :
    ∃ P : Configuration (2^(s+1)+1), GeneralPosition P ∧ Envelope.tri (s+1) ≤ tr P := by
  obtain ⟨P, hp⟩ := koch_geometry (s+1)
  obtain ⟨U, cu, hu⟩ := upper_trees combine local_rule (s+1)
  obtain ⟨L, cl, hl⟩ := upper_trees combine local_rule s
  refine ⟨P, hp.1, ?_⟩
  rw [Envelope.tri, Envelope.fullL_step, ← cu, ← cl]
  exact trees_count s P hp U L hu hl

theorem tri_le_max (s : ℕ) : Envelope.tri (s+1) ≤ trMax (2^(s+1)+1) := by
  obtain ⟨_, hp, hc⟩ := construct s
  exact hc.trans (tr_le_trMax hp)

theorem construct_growth : ENNReal.ofReal Envelope.rate ≤ growth := rate_le_growth tri_le_max

/-- A direct lower bound in natural numbers, holding at every sufficiently
large level. This version does not require boundedness of the limsup. -/
theorem eventual_points {q d : ℕ} (hd : 0 < d) (h : (q:ℝ) / d < Envelope.rate) :
    ∀ᶠ s in atTop, ∃ P : Configuration (2^(s+1)+1), GeneralPosition P ∧
      q^(2^(s+1)+1) < d^(2^(s+1)+1) * tr P := by
  filter_upwards [root_limit.eventually (lt_mem_nhds h)] with s hs
  obtain ⟨P,hp,hc⟩ := construct s
  refine ⟨P, hp, ?_⟩
  set n := 2^(s+1)+1
  have hn : n ≠ 0 := by unfold n; omega
  have hroot : (q:ℝ) / d < rootCount n (Envelope.tri (s+1)) := hs
  have hpow := pow_lt_pow_left₀ hroot
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn
  unfold rootCount at hpow
  rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn, div_pow] at hpow
  have hd' : 0 < (d:ℝ)^n := pow_pos (by exact_mod_cast hd) _
  have hx := (div_lt_iff₀ hd').mp (hpow.trans_le (Nat.cast_le.mpr hc))
  rw [mul_comm] at hx
  exact_mod_cast hx

end Koch
