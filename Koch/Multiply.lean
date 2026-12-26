module
public import Koch.Maximal
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod

/-!
Two separated drawings can be completed simultaneously. A chosen completion
retains the two original triangulations, which can be recovered by restricting
the vertex labels. This argument also applies if either block is empty.
-/

@[expose] public section
namespace Koch
namespace Multiply

variable {m n k : ℕ}

lemma translate (Q : Configuration n) (v : Point) :
    tr (fun j => Q j + v) = tr Q := by
  classical
  rw [show (fun j => Q j + v) = (fun j => v + Q j) by
      funext j
      exact add_comm _ _]
  have h : Triangulation (fun j => v + Q j) = Triangulation Q := by
    funext G
    simp only [Triangulation, PlaneGraph, ← openSegment_translate_image,
      Set.disjoint_image_iff (add_right_injective v)]
  simp only [tr, h]

lemma separated {P : Configuration m} {Q : Configuration n}
    (h : ∀ i j, (P i).1 < (Q j).1) (i j : Fin m) (k l : Fin n) :
    Disjoint (openSegment ℝ (P i) (P j)) (openSegment ℝ (Q k) (Q l)) := by
  apply Set.disjoint_left.mpr
  intro z hz hq
  have far (u : Fin n) : z.1 < (Q u).1 := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
    change a * (P i).1 + b * (P j).1 < (Q u).1
    have hh := add_lt_add (mul_lt_mul_of_pos_left (h i u) ha)
      (mul_lt_mul_of_pos_left (h j u) hb)
    rwa [← add_mul, hab, one_mul] at hh
  have lt : z.1 < z.1 := by
    have hk := far k
    have hl := far l
    obtain ⟨a,b,ha,hb,hab,he⟩ := hq
    have hh := add_lt_add (mul_lt_mul_of_pos_left hk ha)
      (mul_lt_mul_of_pos_left hl hb)
    rw [← add_mul, hab, one_mul] at hh
    change z.1 < (a • Q k + b • Q l).1 at hh
    rwa [he] at hh
  exact lt_irrefl _ lt

def labels (f : Fin m → Fin k) (e : Fin m × Fin m) := (f e.1, f e.2)

lemma embedded {P : Configuration m} {R : Configuration k}
    (f : Fin m → Fin k) (hf : StrictMono f) (hr : ∀ i, R (f i) = P i)
    {G : Edges m} (hg : PlaneGraph P G) :
    PlaneGraph R (G.image (labels f)) := by
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact hf (hg.1 _ ha)
  · intro e he e' he' hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he'
    simpa only [labels, hr] using hg.2 a ha b hb (fun heq => hne (congrArg (labels f) heq))

lemma recovered {P : Configuration m} {R : Configuration k}
    (f : Fin m → Fin k) (hf : StrictMono f) (hr : ∀ i, R (f i) = P i)
    {G H : Edges m} {T : Edges k} (ht : PlaneGraph R T)
    (hg : Triangulation P G) (hh : Triangulation P H)
    (eg : G.image (labels f) ⊆ T) (eh : H.image (labels f) ⊆ T) :
    G = H := by
  have em (e) (he : e ∈ G ∪ H) : labels f e ∈ T := by
    rcases Finset.mem_union.mp he with h | h
    · exact eg (Finset.mem_image.mpr ⟨e,h,rfl⟩)
    · exact eh (Finset.mem_image.mpr ⟨e,h,rfl⟩)
  have both : PlaneGraph P (G ∪ H) := by
    constructor
    · exact fun _ he => hf.lt_iff_lt.mp (ht.1 _ (em _ he))
    · intro a ha b hb hne
      have hne' : labels f a ≠ labels f b := by
        intro he
        exact hne (Prod.ext (hf.injective (congrArg Prod.fst he))
          (hf.injective (congrArg Prod.snd he)))
      simpa only [labels, hr] using ht.2 _ (em _ ha) _ (em _ hb) hne'
  exact (hg.2 _ both Finset.subset_union_left).symm.trans
    (hh.2 _ both Finset.subset_union_right)

lemma extend {P : Configuration m} {Q : Configuration n}
    (h : ∀ i j, (P i).1 < (Q j).1) {G : Edges m} {H : Edges n}
    (hg : PlaneGraph P G) (hh : PlaneGraph Q H) :
    ∃ T : Edges (m+n), Triangulation (Fin.append P Q) T ∧
      G.image (labels (Fin.castAdd n)) ⊆ T ∧ H.image (labels (Fin.natAdd m)) ⊆ T := by
  let A := G.image (labels (Fin.castAdd n))
  let B := H.image (labels (Fin.natAdd m))
  let R := Fin.append P Q
  have ha : PlaneGraph R A :=
    embedded _ (Fin.strictMono_castAdd n) (Fin.append_left P Q) hg
  have hb : PlaneGraph R B :=
    embedded _ (Fin.strictMono_natAdd m) (Fin.append_right P Q) hh
  have cross : ∀ e ∈ A, ∀ f ∈ B,
      Disjoint (openSegment ℝ (R e.1) (R e.2)) (openSegment ℝ (R f.1) (R f.2)) := by
    intro e he f hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hf
    simpa only [R, labels, Fin.append_left, Fin.append_right] using
      separated h x.1 x.2 y.1 y.2
  have hu : PlaneGraph R (A ∪ B) := by
    constructor
    · exact fun _ he => (Finset.mem_union.mp he).elim (ha.1 _) (hb.1 _)
    · intro e he f hf hne
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp hf with hf | hf
      · exact ha.2 e he f hf hne
      · exact cross e he f hf
      · exact (cross f hf e he).symm
      · exact hb.2 e he f hf hne
  obtain ⟨T,ht,hs⟩ := exists_triangulation_superset hu
  exact ⟨T,ht, fun _ he => hs (Finset.mem_union_left _ he),
    fun _ he => hs (Finset.mem_union_right _ he)⟩

lemma product (P : Configuration m) (Q : Configuration n)
    (h : ∀ i j, (P i).1 < (Q j).1) :
    tr P * tr Q ≤ tr (Fin.append P Q) := by
  classical
  let X := Finset.univ.filter (Triangulation P) ×ˢ Finset.univ.filter (Triangulation Q)
  let Y := Finset.univ.filter (Triangulation (Fin.append P Q))
  have ok (x : ↥X) : Triangulation P x.val.1 ∧ Triangulation Q x.val.2 := by
    simpa only [X, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] using
      x.property
  have ext (x : ↥X) : ∃ t : ↥Y, x.val.1.image (labels (Fin.castAdd n)) ⊆ t.val ∧
      x.val.2.image (labels (Fin.natAdd m)) ⊆ t.val := by
    obtain ⟨T,ht,hs⟩ := extend h (ok x).1.1 (ok x).2.1
    exact ⟨⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩, hs⟩
  let f : ↥X → ↥Y := fun x => (ext x).choose
  have hinj : Function.Injective f := by
    intro x y heq
    have hx : x.val.1.image (labels (Fin.castAdd n)) ⊆ (f x).val ∧
        x.val.2.image (labels (Fin.natAdd m)) ⊆ (f x).val := (ext x).choose_spec
    rw [heq] at hx
    have hy := (ext y).choose_spec
    have ht : PlaneGraph (Fin.append P Q) (f y).val :=
      (Finset.mem_filter.mp (f y).property).2.1
    apply Subtype.ext
    apply Prod.ext
    · exact recovered _ (Fin.strictMono_castAdd n) (Fin.append_left P Q)
        ht (ok x).1 (ok y).1 hx.1 hy.1
    · exact recovered _ (Fin.strictMono_natAdd m) (Fin.append_right P Q)
        ht (ok x).2 (ok y).2 hx.2 hy.2
  simpa only [X, Y, Finset.card_product, tr] using Finset.card_le_card_of_injective hinj

end Multiply

/-- Translating the second block into a disjoint horizontal range permits
independent choices of triangulations of the two blocks. -/
theorem multiply {m n : ℕ} (P : Configuration m) (Q : Configuration n) (v : Point)
    (h : ∀ i j, (P i).1 < (Q j + v).1) :
    tr P * tr Q ≤ tr (Fin.append P (fun j => Q j + v)) := by
  rw [← Multiply.translate Q v]
  exact Multiply.product P _ h

end Koch
