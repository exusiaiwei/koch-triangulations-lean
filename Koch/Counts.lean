module
public import Koch.Envelope
public import Koch.Forests
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Global finite counting from the local forest rule. The disjointness
condition prevents two distinct child pairs from producing the same parent.
-/
@[expose] public section
namespace Koch
open Finset

variable (combine : Bool → Forest → Forest → Finset Forest)

/-- Recursively build the two families of forests from one unit edge. -/
def families : ℕ → Bool → Finset Forest
  | 0, _ => {[.leaf]}
  | s+1, b =>
    let F := families s (!b)
    (F ×ˢ F).biUnion fun p => combine b p.1 p.2

variable (hc : LocalRule combine)

include hc in
lemma families_valid {s : ℕ} {b : Bool} {z : Forest} (hz : z ∈ families combine s b) :
    Forest.OK s b z := by
  induction s generalizing b z with
  | zero =>
    rw [families, mem_singleton] at hz
    exact hz.symm ▸ seed_ok b
  | succ s ih =>
    rw [families] at hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    exact hc.valid (ih hl) (ih hr) hz

include hc in
lemma families_disjoint (s : ℕ) (b : Bool) :
    Set.PairwiseDisjoint
      (↑(families combine s (!b) ×ˢ families combine s (!b)) : Set (Forest × Forest))
      (fun p => combine b p.1 p.2) := by
  intro x hx y hy hxy
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  obtain ⟨hl',hr'⟩ := mem_product.mp hy
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have eq := hc.unique (families_valid combine hc hl) (families_valid combine hc hr)
    (families_valid combine hc hl') (families_valid combine hc hr') hz hz'
  exact hxy (Prod.ext eq.1 eq.2)

private lemma sum_join (F : Finset Forest) (p : Profile)
    (hp : ∀ g, (∑ z ∈ F, g z.length) = p g)
    (K : ℕ → ℕ → Profile) (f : Test) :
    (∑ l ∈ F, ∑ r ∈ F, K l.length r.length f) = join K p p f := by
  unfold join
  rw [← hp]
  exact sum_congr rfl fun l _ => hp (fun j => K l.length j f)

include hc in
theorem families_weight (s : ℕ) (b : Bool) (f : Test) :
    (∑ z ∈ families combine s b, f z.length) =
      (if b then (raw s).1 else (raw s).2) f := by
  induction s generalizing b f with
  | zero => simp [families,raw]
  | succ s ih =>
    rw [families]
    rw [sum_biUnion (families_disjoint combine hc s b), sum_product]
    simp only [hc.weight]
    cases b with
    | false => exact sum_join _ _ (ih true) plus f
    | true => exact sum_join _ _ (ih false) convex f

include hc in
theorem upper_trees (s : ℕ) :
    ∃ U : Finset Tree, U.card = Envelope.fullU s ∧
      ∀ t ∈ U, t.len = 2^s ∧ t.Fits (side s true) 0 := by
  let F := (families combine s true).filter (fun z => z.length = 1)
  let first : Forest → Tree := fun z => z.headD .leaf
  have one_tree {z : Forest} (hz : z ∈ F) : z = [first z] := by
    obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp (mem_filter.mp hz).2
    rw [ht]
    rfl
  refine ⟨F.image first, ?_, ?_⟩
  · have hinj : Set.InjOn first (↑F : Set Forest) := by
      intro x hx y hy h
      exact (one_tree hx).trans ((congrArg (fun t => [t]) h).trans (one_tree hy).symm)
    rw [card_image_iff.mpr hinj]
    have h := families_weight combine hc s true (Envelope.point 1)
    change F.card = (raw s).1 (Envelope.point 1)
    unfold F
    rw [card_eq_sum_ones, sum_filter]
    exact h
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    apply single_ok
    rw [← one_tree hz]
    exact families_valid combine hc (mem_filter.mp hz).1

end Koch
