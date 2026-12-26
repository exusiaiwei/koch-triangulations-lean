module
public import Koch.Realized
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
Extending trees to triangulations. Each internal node supplies a chord
between the endpoints of its interval. The root split can be recovered
even after extending the drawing to a maximal plane graph, since two
different splits prescribe crossing chords on the same side.
-/

@[expose] public section
namespace Koch
namespace Tree

/-- Chords contributed by internal nodes, with first vertex at `x`. -/
def Chord : Tree → ℕ → ℕ → ℕ → Prop
  | leaf, _, _, _ => False
  | fork a b, x, i, j =>
      (i = x ∧ j = x + (a.len + b.len)) ∨ a.Chord x i j ∨ b.Chord (x + a.len) i j

variable {x i j k l : ℕ} {t u : Tree}

lemma chord_root (t : Tree) (x : ℕ) (h : 2 ≤ t.len) :
    t.Chord x x (x + t.len) := by
  cases t with
  | leaf => simp [len] at h
  | fork a b => exact Or.inl ⟨rfl, rfl⟩

lemma Chord.bounds (h : t.Chord x i j) :
    x ≤ i ∧ i < j ∧ j ≤ x + t.len := by
  induction t generalizing x with
  | leaf => contradiction
  | fork a b ha hb =>
    rw [len]
    rcases h with ⟨rfl,rfl⟩ | h | h
    · have := a.len_pos
      omega
    · have := ha h
      omega
    · have := hb h
      omega

lemma Chord.allowed {A : ℕ → ℕ → Prop} (h : t.Chord x i j) (hf : t.Fits A x) :
    A i j := by
  induction t generalizing x with
  | leaf => contradiction
  | fork a b ha hb =>
    rcases h with ⟨rfl,rfl⟩ | h | h
    · exact hf.1
    · exact ha h hf.2.1
    · exact hb h hf.2.2

lemma Chord.nested (h : t.Chord x i j) (g : t.Chord x k l) :
    ¬inter i j k l := by
  induction t generalizing x with
  | leaf => contradiction
  | fork a b ha hb =>
    have h₁ := h.bounds
    have h₂ := g.bounds
    rw [len] at h₁ h₂
    rcases h with ⟨rfl,rfl⟩ | h | h
    · unfold inter; omega
    · rcases g with ⟨rfl,rfl⟩ | g | g
      · unfold inter; omega
      · exact ha h g
      · have := h.bounds
        have := g.bounds
        unfold inter; omega
    · rcases g with ⟨rfl,rfl⟩ | g | g
      · unfold inter; omega
      · have := h.bounds
        have := g.bounds
        unfold inter; omega
      · exact hb h g

/-- Two trees of equal length whose chords never interleave have identical
root splits, and hence identical left and right subtrees recursively. -/
lemma eq_of_compatible (h : t.len = u.len)
    (hc : ∀ i j k l, t.Chord x i j → u.Chord x k l → ¬inter i j k l) :
    t = u := by
  induction t generalizing x u with
  | leaf =>
    cases u with
    | leaf => rfl
    | fork c d =>
      have := c.len_pos
      have := d.len_pos
      rw [len, len] at h
      omega
  | fork a b ha hb =>
    have ha' := a.len_pos
    have hb' := b.len_pos
    cases u with
    | leaf => rw [len, len] at h; omega
    | fork c d =>
      have hc' := c.len_pos
      have hd' := d.len_pos
      rw [len, len] at h
      have he : a.len = c.len := by
        rcases lt_trichotomy a.len c.len with h' | h' | h'
        · exact False.elim (hc _ _ _ _
            (Or.inr (Or.inr (chord_root b (x+a.len) (by omega))))
            (Or.inr (Or.inl (chord_root c x (by omega)))) (Or.inr (by omega)))
        · exact h'
        · exact False.elim (hc _ _ _ _
            (Or.inr (Or.inl (chord_root a x (by omega))))
            (Or.inr (Or.inr (chord_root d (x+c.len) (by omega)))) (Or.inl (by omega)))
      have hl : a = c := by
        apply ha (x:=x) he
        exact fun i j k l f g => hc i j k l (.inr (.inl f)) (.inr (.inl g))
      subst c
      have hr : b = d := by
        apply hb (x:=x+a.len) (by omega)
        exact fun i j k l f g => hc i j k l (.inr (.inr f)) (.inr (.inr g))
      rw [hr]

end Tree

/-- Every plane graph can be completed using the same vertices. -/
lemma exists_triangulation_superset {n : ℕ} {P : Configuration n} {G : Edges n}
    (h : PlaneGraph P G) : ∃ T : Edges n, Triangulation P T ∧ G ⊆ T := by
  classical
  let S := Finset.univ.filter (fun T : Edges n => PlaneGraph P T ∧ G ⊆ T)
  have hg : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, Finset.Subset.refl _⟩
  obtain ⟨T, ht, hm⟩ := Finset.exists_max_image S Finset.card ⟨G, hg⟩
  obtain ⟨hp, hs⟩ := (Finset.mem_filter.mp ht).2
  refine ⟨T, ⟨hp, ?_⟩, hs⟩
  intro H hH hT
  exact (Finset.eq_of_subset_of_card_le hT (hm H (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hH, fun _ he => hT (hs he)⟩))).symm

/-- The drawing contains every edge prescribed by the relation `E`. -/
def Carries {n : ℕ} (T : Edges n) (E : ℕ → ℕ → Prop) : Prop :=
  ∀ i j, E i j → ∃ a b : Fin n, a.val = i ∧ b.val = j ∧ (a,b) ∈ T

variable {s : ℕ} {P : Configuration (2^s+1)}

lemma extend_chords (h : Realized s P) (E : ℕ → ℕ → Prop)
    (hb : ∀ i j, E i j → i < j ∧ j ≤ 2^s)
    (hc : ∀ i j k l, E i j → E k l → color s i j = color s k l → ¬inter i j k l) :
    ∃ T : Edges (2^s+1), Triangulation P T ∧ Carries T E := by
  classical
  let G : Edges (2^s+1) := Finset.univ.filter (fun e => E e.1.val e.2.val)
  have he : ∀ e ∈ G, E e.1.val e.2.val := fun _ h => (Finset.mem_filter.mp h).2
  have hp : PlaneGraph P G := by
    have hg : ∀ e ∈ G, e.1 < e.2 := fun _ g => (hb _ _ (he _ g)).1
    refine ⟨hg, ?_⟩
    rintro ⟨i,j⟩ e ⟨k,l⟩ f g
    by_contra hn
    obtain ⟨heq, hcross⟩ := (h.2 i j k l (hg _ e) (hg _ f) g).mp hn
    exact hc _ _ _ _ (he _ e) (he _ f) heq hcross
  obtain ⟨T,ht,hs⟩ := exists_triangulation_superset hp
  refine ⟨T,ht,?_⟩
  intro i j e
  have := hb i j e
  exact ⟨⟨i,by omega⟩, ⟨j,by omega⟩, rfl, rfl,
    hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)⟩

lemma tree_unique (h : Realized s P) {T : Edges (2^s+1)} (hp : PlaneGraph P T)
    {a b : Tree} {v : Bool} {x : ℕ} (hlen : a.len = b.len)
    (ha : a.Fits (side s v) x) (hb : b.Fits (side s v) x)
    (ca : Carries T (a.Chord x)) (cb : Carries T (b.Chord x)) :
    a = b := by
  apply Tree.eq_of_compatible (x:=x) hlen
  intro i j k l e f hc
  obtain ⟨p,q,rfl,rfl,h₁⟩ := ca i j e
  obtain ⟨r,t,rfl,rfl,h₂⟩ := cb k l f
  have hn : (p,q) ≠ (r,t) := by
    intro he
    cases he
    unfold inter at hc
    omega
  have hsame : color s p.val q.val = color s r.val t.val :=
    (show color s p.val q.val = v from e.allowed ha).trans
      (show color s r.val t.val = v from f.allowed hb).symm
  exact (h.2 p q r t (hp.1 _ h₁) (hp.1 _ h₂) hn).mpr ⟨hsame,hc⟩ (hp.2 _ h₁ _ h₂ hn)

lemma extend_three (h : Realized s P) (u l r : Tree) (m : ℕ)
    (hu : u.len = 2^s ∧ u.Fits (side s true) 0)
    (hl : l.len = m ∧ l.Fits (side s false) 0)
    (hr : m + r.len = 2^s ∧ r.Fits (side s false) m) :
    ∃ T : Edges (2^s+1), Triangulation P T ∧
      Carries T (u.Chord 0) ∧ Carries T (l.Chord 0) ∧ Carries T (r.Chord m) := by
  let E := fun i j => u.Chord 0 i j ∨ l.Chord 0 i j ∨ r.Chord m i j
  have hb : ∀ i j, E i j → i < j ∧ j ≤ 2^s := by
    intro i j e
    have := hu.1
    have := hl.1
    have := hr.1
    rcases e with e | e | e <;> have := e.bounds <;> omega
  have hc : ∀ i j k t, E i j → E k t → color s i j = color s k t → ¬inter i j k t := by
    intro i j k t e f heq
    have dis : ∀ i j k t, u.Chord 0 i j → (l.Chord 0 k t ∨ r.Chord m k t) →
        color s i j ≠ color s k t := by
      intro i j k t a b
      have h₁ : color s i j = true := a.allowed hu.2
      have h₂ : color s k t = false := b.elim (fun x => x.allowed hl.2) (fun x => x.allowed hr.2)
      simp [h₁,h₂]
    rcases e with e | e <;> rcases f with f | f
    · exact e.nested f
    · exact False.elim (dis i j k t e f heq)
    · exact False.elim (dis k t i j f e heq.symm)
    · have := hl.1
      rcases e with e | e <;> rcases f with f | f
      · exact e.nested f
      · have := e.bounds
        have := f.bounds
        unfold inter; omega
      · have := e.bounds
        have := f.bounds
        unfold inter; omega
      · exact e.nested f
  obtain ⟨T,ht,he⟩ := extend_chords h E hb hc
  exact ⟨T,ht, fun i j a => he i j (.inl a),
    fun i j a => he i j (.inr (.inl a)), fun i j a => he i j (.inr (.inr a))⟩

/-- Count triangulations by independently choosing one upper tree and two
lower trees (one on each half). The chosen maximal extensions are distinct
regardless of how the extension is selected. -/
theorem trees_count (s : ℕ) (P : Configuration (2^(s+1)+1)) (h : Realized (s+1) P)
    (U L : Finset Tree)
    (hu : ∀ t ∈ U, t.len = 2^(s+1) ∧ t.Fits (side (s+1) true) 0)
    (hl : ∀ t ∈ L, t.len = 2^s ∧ t.Fits (side s true) 0) :
    U.card * L.card^2 ≤ tr P := by
  classical
  let X := U ×ˢ (L ×ˢ L)
  let Y := Finset.univ.filter (Triangulation P)
  have leaves (x : ↥X) : x.val.1 ∈ U ∧ x.val.2.1 ∈ L ∧ x.val.2.2 ∈ L := by
    simpa only [X, Finset.mem_product] using x.property
  have lu (x : ↥X) := hu _ (leaves x).1
  have ll (x : ↥X) := hl _ (leaves x).2.1
  have lr (x : ↥X) := hl _ (leaves x).2.2
  have ext (x : ↥X) : ∃ T : ↥Y,
      Carries T.val (x.val.1.Chord 0) ∧ Carries T.val (x.val.2.1.Chord 0) ∧
        Carries T.val (x.val.2.2.Chord (2^s)) := by
    obtain ⟨T,ht,he⟩ := extend_three h x.val.1 x.val.2.1 x.val.2.2 (2^s)
      (lu x) ⟨(ll x).1, Tree.fits_left (ll x).2 (ll x).1⟩
      ⟨by rw [(lr x).1, pow_succ, Nat.mul_two], Tree.fits_right (lr x).2 (lr x).1⟩
    exact ⟨⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩, he⟩
  let f : ↥X → ↥Y := fun x => (ext x).choose
  have inj : Function.Injective f := by
    intro x y heq
    have hx : Carries (f x).val (x.val.1.Chord 0) ∧
        Carries (f x).val (x.val.2.1.Chord 0) ∧ Carries (f x).val (x.val.2.2.Chord (2^s)) :=
      (ext x).choose_spec
    have hy := (ext y).choose_spec
    rw [heq] at hx
    have hp : PlaneGraph P (f y).val := (Finset.mem_filter.mp (f y).property).2.1
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact tree_unique h hp ((lu x).1.trans (lu y).1.symm) (lu x).2 (lu y).2 hx.1 hy.1
    · exact tree_unique h hp ((ll x).1.trans (ll y).1.symm)
        (Tree.fits_left (ll x).2 (ll x).1) (Tree.fits_left (ll y).2 (ll y).1) hx.2.1 hy.2.1
    · exact tree_unique h hp ((lr x).1.trans (lr y).1.symm)
        (Tree.fits_right (lr x).2 (lr x).1) (Tree.fits_right (lr y).2 (lr y).1) hx.2.2 hy.2.2
  simpa only [X, Y, Finset.card_product, pow_two, tr] using Finset.card_le_card_of_injective inj

end Koch
