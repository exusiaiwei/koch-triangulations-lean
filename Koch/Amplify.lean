module
public import Koch.Construction
public import Koch.Multiply
public import Koch.Separate
public import Koch.AllSizes

@[expose] public section
namespace Koch
open Filter

lemma trMax_pos (n : ℕ) : 0 < trMax n := by
  classical
  obtain ⟨P, _, hP⟩ := trMax_mem n
  have he : PlaneGraph P ∅ := by simp [PlaneGraph]
  obtain ⟨T, ht, _⟩ := exists_triangulation_superset he
  rw [← hP]
  exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

/-- Two maximizers may be translated into separated horizontal strips
with no new collinear triples. Complete the union of their triangulations. -/
theorem supermultiplicative (m n : ℕ) : trMax m * trMax n ≤ trMax (m+n) := by
  obtain ⟨P, hp, ep⟩ := trMax_mem m
  obtain ⟨Q, hq, eq⟩ := trMax_mem n
  obtain ⟨v, hgp, hsep⟩ := separate P Q hp hq
  rw [← ep, ← eq]
  exact (multiply P Q v hsep).trans (tr_le_trMax hgp)

theorem eventual_all {q d : ℕ} (hd : 0 < d) (h : (q:ℝ) / d < Envelope.rate) :
    ∀ᶠ n in atTop, ∃ P : Configuration n, GeneralPosition P ∧ q^n < d^n * tr P :=
  all_sizes supermultiplicative trMax_pos tri_le_max hd h

end Koch
