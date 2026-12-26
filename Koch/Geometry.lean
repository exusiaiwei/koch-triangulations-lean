module
public import Koch.Bridge
public import Koch.Realized
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-!
Geometric realization of the alternating Koch color pattern and its
crossing rule. Every chain vertex has first coordinate equal to its index.
-/
@[expose] public section
noncomputable section
namespace Koch
namespace Geom

abbrev Height := ℕ → ℝ
def pt (y : Height) (i : ℕ) : Point := (i, y i)

def Sign (c : Bool) (x : ℝ) : Prop := if c then 0 < x else x < 0

def Realizes (s : ℕ) (y : Height) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → k ≤ 2^s →
    Sign (color s i k) (orient (pt y i) (pt y j) (pt y k))

variable {s i j k l m : ℕ} {y : Height} {c : Bool} {v : ℝ}

lemma Sign.neg (h : Sign c v) : Sign (!c) (-v) := by
  cases c <;> simpa [Sign] using h

/-- Two reflected copies joined at index m. The shear t is applied only
to the right copy. The two formulas coincide at their common vertex. -/
def splice (m : ℕ) (y : Height) (t : ℝ) : Height :=
  fun i => if i ≤ m then -y i else -y m - y (i-m) + y 0 + t*((i:ℝ)-m)

lemma splice_left (hi : i ≤ m) (t : ℝ) : splice m y t i = -y i := by
  simp [splice, hi]

lemma splice_right (hi : m ≤ i) (t : ℝ) :
    splice m y t i = -y m - y (i-m) + y 0 + t*((i:ℝ)-m) := by
  rcases hi.eq_or_lt with rfl | h
  · simp [splice]
  · simp [splice, h.not_ge]

lemma orient_left (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m) (t : ℝ) :
    orient (pt (splice m y t) i) (pt (splice m y t) j) (pt (splice m y t) k) =
    -orient (pt y i) (pt y j) (pt y k) := by
  simp only [pt, orient, splice_left hi, splice_left hj, splice_left hk]
  ring

lemma orient_right (hi : m ≤ i) (hj : m ≤ j) (hk : m ≤ k) (t : ℝ) :
    orient (pt (splice m y t) i) (pt (splice m y t) j) (pt (splice m y t) k) =
    -orient (pt y (i-m)) (pt y (j-m)) (pt y (k-m)) := by
  simp only [pt, orient, splice_right hi, splice_right hj, splice_right hk,
    Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_sub hk]
  ring

lemma orient_cross (hi : i < m) (hk : m < k) (hij : i < j) (hjk : j < k)
    (t : ℝ) (ht : 0 ≤ t) :
    orient (pt (splice m y 0) i) (pt (splice m y 0) j) (pt (splice m y 0) k) + t ≤
      orient (pt (splice m y t) i) (pt (splice m y t) j) (pt (splice m y t) k) := by
  have grow (a b c d : ℕ) (hab : a < b) (hcd : c < d) :
      t ≤ t * (((b:ℝ)-a)*((d:ℝ)-c)) := by
    have hu : (1:ℝ) ≤ (b:ℝ)-a := by
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hab
    have hv : (1:ℝ) ≤ (d:ℝ)-c := by
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hcd
    exact le_mul_of_one_le_right ht (one_le_mul_of_one_le_of_one_le hu hv)
  rcases Nat.le_total j m with h | h
  · simp only [orient, pt, splice_left hi.le, splice_left h, splice_right hk.le]
    linarith only [grow i j m k hij hk]
  · simp only [orient, pt, splice_left hi.le, splice_right h, splice_right hk.le]
    linarith only [grow i m j k hi hjk]

lemma choose_shear (m : ℕ) (y : Height) :
    ∃ t : ℝ, ∀ i j k : ℕ, i < m → m < k → i < j → j < k → k ≤ 2*m →
      0 < orient (pt (splice m y t) i) (pt (splice m y t) j) (pt (splice m y t) k) := by
  let p := pt (splice m y 0)
  let F : Fin (2*m+1) × Fin (2*m+1) × Fin (2*m+1) → ℝ :=
    fun t => -orient (p t.1.val) (p t.2.1.val) (p t.2.2.val)
  obtain ⟨b, hb⟩ := (Set.finite_range F).bddAbove
  refine ⟨max b 0 + 1, ?_⟩
  intro i j k hi hk hij hjk hkm
  let u : Fin (2*m+1) × Fin (2*m+1) × Fin (2*m+1) :=
    (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩)
  have hlo : -orient (p i) (p j) (p k) ≤ max b 0 :=
    (hb (Set.mem_range_self (f:=F) u)).trans (le_max_left _ _)
  have ht : 0 ≤ max b 0 + 1 := add_nonneg (le_max_right _ _) zero_le_one
  refine lt_of_lt_of_le ?_ (orient_cross hi hk hij hjk _ ht)
  change 0 < orient (p i) (p j) (p k) + (max b 0 + 1)
  linarith only [hlo]

theorem realize (s : ℕ) : ∃ y : Height, Realizes s y := by
  induction s with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro i j k hij hjk hk
    rw [pow_zero] at hk
    omega
  | succ s ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨t, ht⟩ := choose_shear (2^s) y
    refine ⟨splice (2^s) y t, ?_⟩
    intro i j k hij hjk hk
    rw [pow_succ'] at hk
    rw [color]
    split
    · next h =>
      rw [orient_left (by omega) (by omega) h]
      exact (hy i j k hij hjk h).neg
    · split
      · next h =>
        rw [orient_right h (by omega) (by omega)]
        exact (hy _ _ _ (by omega) (by omega) (by omega)).neg
      · exact ht i j k (by omega) (by omega) hij hjk hk

lemma Sign.ne (h : Sign c v) : v ≠ 0 := by
  cases c <;> simp [Sign] at h
  · exact h.ne
  · exact h.ne'

lemma orient_swap (p q r : Point) : orient p q r = -orient q p r := by
  unfold orient
  ring

lemma orient_end (p q r : Point) : orient p q r = -orient p r q := by
  unfold orient
  ring

lemma Realizes.gp (hy : Realizes s y) :
    GeneralPosition (fun i : Fin (2^s+1) => pt y i.val) := by
  have ordered (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ 2^s) :
      orient (pt y i) (pt y j) (pt y k) ≠ 0 := (hy _ _ _ hij hjk hk).ne
  have left (i j k : ℕ) (hij : i < j) (hik : i < k) (hjk : j ≠ k)
      (hj : j ≤ 2^s) (hk : k ≤ 2^s) :
      orient (pt y i) (pt y j) (pt y k) ≠ 0 := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact ordered _ _ _ hij h hk
    · rw [orient_end, neg_ne_zero]
      exact ordered _ _ _ hik h hj
  constructor
  · intro i j h
    exact Fin.ext (Nat.cast_injective (R:=ℝ) (congrArg Prod.fst h))
  · intro i j k hij hjk hik
    rcases lt_trichotomy i j with h | h | h
    · rcases lt_or_gt_of_ne hik with h' | h'
      · exact left _ _ _ h h' (by omega) (by omega) (by omega)
      · rw [orient_end, orient_swap (pt y i.val), neg_ne_zero, neg_ne_zero]
        exact ordered _ _ _ h' h (by omega)
    · contradiction
    · rw [orient_swap, neg_ne_zero]
      rcases lt_or_gt_of_ne hjk with h' | h'
      · exact left _ _ _ h h' (by omega) (by omega) (by omega)
      · rw [orient_end, orient_swap (pt y j.val), neg_ne_zero, neg_ne_zero]
        exact ordered _ _ _ h' h (by omega)

/-- Height of the line through the vertices at i and j. -/
def line (y : Height) (i j : ℕ) (x : ℝ) :=
  y i + (y j - y i) / ((j:ℝ)-i) * (x-i)

lemma line_left : line y i j i = y i := by simp [line]

lemma line_right (hij : i < j) : line y i j j = y j := by
  have h : (j:ℝ)-i ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hij)).ne'
  rw [line, div_mul_cancel₀ _ h]
  ring

lemma orient_line (hij : i < j) :
    orient (pt y i) (pt y k) (pt y j) = ((j:ℝ)-i) * (line y i j k - y k) := by
  have h : (j:ℝ)-i ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hij)).ne'
  simp only [pt, orient, line]
  field_simp
  ring

lemma Realizes.side (hy : Realizes s y) (hik : i < k) (hkj : k < j) (hj : j ≤ 2^s) :
    Sign (color s i j) (line y i j k - y k) := by
  have h := hy _ _ _ hik hkj hj
  rw [orient_line (hik.trans hkj)] at h
  have hp : (0:ℝ) < (j:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr (hik.trans hkj))
  cases hcol : color s i j <;> rw [hcol] at h <;> simp only [Sign] at h ⊢
  · exact lt_of_not_ge (fun h' => (not_lt_of_ge (mul_nonneg hp.le h')) h)
  · exact (mul_pos_iff_of_pos_left hp).mp h

lemma mem_edge (hij : i < j) {p : Point} :
    p ∈ openSegment ℝ (pt y i) (pt y j) ↔
      (i:ℝ) < p.1 ∧ p.1 < j ∧ line y i j p.1 = p.2 := by
  have hp : (0:ℝ) < (j:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, pt]
    rw [show a = 1-b by linarith only [hab]]
    refine ⟨?_, ?_, ?_⟩
    · linarith only [mul_pos hb hp]
    · have h : 0 < 1-b := by linarith only [ha, hab]
      linarith only [mul_pos h hp]
    · unfold line
      field_simp
      ring
  · rintro ⟨ha, hb, hc⟩
    refine ⟨((j:ℝ)-p.1)/((j:ℝ)-i), (p.1-i)/((j:ℝ)-i),
      div_pos (sub_pos.mpr hb) hp, div_pos (sub_pos.mpr ha) hp, ?_, ?_⟩
    · field_simp
      ring
    · apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, pt]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, pt]
        rw [← hc]
        unfold line
        field_simp
        ring

def Cross (y : Height) (i j k l : ℕ) : Prop :=
  ¬Disjoint (openSegment ℝ (pt y i) (pt y j)) (openSegment ℝ (pt y k) (pt y l))

lemma cross_swap : Cross y i j k l ↔ Cross y k l i j := by
  unfold Cross
  rw [disjoint_comm]

lemma cross_iff (hij : i < j) (hkl : k < l) :
    Cross y i j k l ↔ ∃ x : ℝ, (i:ℝ) < x ∧ x < j ∧ (k:ℝ) < x ∧ x < l ∧
      line y i j x = line y k l x := by
  rw [Cross, Set.not_disjoint_iff]
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨h₁, h₂, hp⟩ := (mem_edge hij).mp hp
    obtain ⟨h₃, h₄, hq⟩ := (mem_edge hkl).mp hq
    exact ⟨p.1, h₁, h₂, h₃, h₄, hp.trans hq.symm⟩
  · rintro ⟨x, h₁, h₂, h₃, h₄, h⟩
    exact ⟨(x, line y k l x), (mem_edge hij).mpr ⟨h₁, h₂, h⟩,
      (mem_edge hkl).mpr ⟨h₃, h₄, rfl⟩⟩

/-- An intersection forces the affine difference of the two heights
to have a vanishing weighted sum at the endpoints of any interval. -/
lemma balance {x : ℝ} (h : line y i j x = line y k l x) (a b : ℝ) :
    (b-x)*(line y i j a - line y k l a) +
    (x-a)*(line y i j b - line y k l b) = 0 := by
  calc
    _ = (b-a)*(line y i j x - line y k l x) := by unfold line; ring
    _ = 0 := by rw [h, sub_self, mul_zero]

lemma Sign.no_balance {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : Sign c u) (hv : Sign c v ∨ v = 0) : a*u + b*v ≠ 0 := by
  cases c <;> simp [Sign] at hu hv
  · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hu)
      (mul_nonpos_of_nonneg_of_nonpos hb.le (hv.elim le_of_lt le_of_eq))).ne
  · exact (add_pos_of_pos_of_nonneg (mul_pos ha hu) (mul_nonneg hb.le (hv.elim le_of_lt (fun h => h.ge)))).ne'

lemma Realizes.weak_side (hy : Realizes s y) (hij : i < j)
    (hik : i ≤ k) (hkj : k ≤ j) (hj : j ≤ 2^s) :
    Sign (color s i j) (line y i j k - y k) ∨ line y i j k - y k = 0 := by
  rcases hik.eq_or_lt with rfl | hl
  · exact Or.inr (by rw [line_left, sub_self])
  rcases hkj.eq_or_lt with rfl | hr
  · exact Or.inr (by rw [line_right hij, sub_self])
  exact Or.inl (hy.side hl hr hj)

lemma Realizes.nested (hy : Realizes s y) (hik : i ≤ k) (hkl : k < l)
    (hlj : l ≤ j) (hj : j ≤ 2^s) (hne : (i,j) ≠ (k,l)) :
    ¬ Cross y i j k l := by
  have hij := lt_of_le_of_lt hik (hkl.trans_le hlj)
  rintro h
  obtain ⟨x, _, _, h₁, h₂, hx⟩ := (cross_iff hij hkl).mp h
  have h := balance hx k l
  rw [line_left (i:=k), line_right hkl] at h
  rcases hik.eq_or_lt with rfl | hik
  · rw [add_comm] at h
    have hlj' : l < j := lt_of_le_of_ne hlj (fun he => hne (by rw [he]))
    exact Sign.no_balance (sub_pos.mpr h₁) (sub_pos.mpr h₂)
      (hy.side hkl hlj' hj) (hy.weak_side hij le_rfl hij.le hj) h
  · exact Sign.no_balance (sub_pos.mpr h₂) (sub_pos.mpr h₁)
      (hy.side hik (hkl.trans_le hlj) hj) (hy.weak_side hij (hik.trans hkl).le hlj hj) h

lemma continuous_line (y : Height) (i j : ℕ) : Continuous (line y i j) :=
  continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

lemma Realizes.interleaved (hy : Realizes s y) (hik : i < k) (hkj : k < j)
    (hjl : j < l) (hl : l ≤ 2^s) :
    Cross y i j k l ↔ color s i j = color s k l := by
  have hij := hik.trans hkj
  have hkl := hkj.trans hjl
  have h₁ := hy.side hik hkj (hjl.le.trans hl)
  have h₂ := (hy.side hkj hjl hl).neg
  rw [neg_sub] at h₂
  rw [cross_iff hij hkl]
  constructor
  · rintro ⟨x, _, hxj, hkx, _, hx⟩
    have h := balance hx k j
    rw [line_left (i:=k), line_right hij] at h
    by_contra hne
    have heq : (!color s k l) = color s i j := by
      cases h₃ : color s i j <;> cases h₄ : color s k l <;> simp_all only [Bool.not_true,
        Bool.not_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true]
    rw [heq] at h₂
    exact Sign.no_balance (sub_pos.mpr hxj) (sub_pos.mpr hkx) h₁ (.inl h₂) h
  · intro heq
    let F (x : ℝ) := line y i j x - line y k l x
    have hf : Continuous F := (continuous_line y i j).sub (continuous_line y k l)
    have hkj' : (k:ℝ) < j := Nat.cast_lt.mpr hkj
    have he : (0:ℝ) ∈ F '' Set.Ioo (k:ℝ) (j:ℝ) := by
      rw [heq] at h₁
      cases hc : color s k l <;> rw [hc] at h₁ h₂
      · apply intermediate_value_Ioo hkj'.le hf.continuousOn
        simp only [F, Set.mem_Ioo, line_left (i:=k), line_right hij]
        exact ⟨h₁, h₂⟩
      · apply intermediate_value_Ioo' hkj'.le hf.continuousOn
        simp only [F, Set.mem_Ioo, line_left (i:=k), line_right hij]
        exact ⟨h₂, h₁⟩
    obtain ⟨x, ⟨hkx, hxj⟩, hx⟩ := he
    exact ⟨x, (Nat.cast_lt.mpr hik).trans hkx, hxj, hkx,
      hxj.trans (Nat.cast_lt.mpr hjl), sub_eq_zero.mp hx⟩

lemma Realizes.cross_ordered (hy : Realizes s y) (hij : i < j) (hkl : k < l)
    (hj : j ≤ 2^s) (hl : l ≤ 2^s) (hne : (i,j) ≠ (k,l)) (hik : i ≤ k)
    (h : Cross y i j k l) : i < k ∧ k < j ∧ j < l := by
  obtain ⟨x, _, hxj, hkx, _⟩ := (cross_iff hij hkl).mp h
  have hkj : k < j := Nat.cast_lt.mp (hkx.trans hxj)
  have hjl : j < l := lt_of_not_ge fun hlj => hy.nested hik hkl hlj hj hne h
  rcases hik.eq_or_lt with rfl | hlt
  · exact (hy.nested le_rfl hij hjl.le hl hne.symm (cross_swap.mp h)).elim
  exact ⟨hlt, hkj, hjl⟩

lemma Realizes.cross (hy : Realizes s y) (hij : i < j) (hkl : k < l)
    (hj : j ≤ 2^s) (hl : l ≤ 2^s) (hne : (i,j) ≠ (k,l)) :
    Cross y i j k l ↔ color s i j = color s k l ∧ inter i j k l := by
  constructor
  · intro h
    rcases Nat.le_total i k with hik | hki
    · obtain ⟨h₁, h₂, h₃⟩ := hy.cross_ordered hij hkl hj hl hne hik h
      exact ⟨(hy.interleaved h₁ h₂ h₃ hl).mp h, .inl ⟨h₁,h₂,h₃⟩⟩
    · have h' := cross_swap.mp h
      obtain ⟨h₁, h₂, h₃⟩ := hy.cross_ordered hkl hij hl hj hne.symm hki h'
      exact ⟨((hy.interleaved h₁ h₂ h₃ hj).mp h').symm, .inr ⟨h₁,h₂,h₃⟩⟩
  · rintro ⟨hc, ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩⟩
    · exact (hy.interleaved h₁ h₂ h₃ hl).mpr hc
    · exact cross_swap.mpr ((hy.interleaved h₁ h₂ h₃ hj).mpr hc.symm)

end Geom

/-- An actual point set in general position realizing the Koch crossing rule. -/
theorem koch_geometry (s : ℕ) : ∃ P : Configuration (2^s+1), Realized s P := by
  obtain ⟨y, hy⟩ := Geom.realize s
  refine ⟨fun i => Geom.pt y i.val, hy.gp, ?_⟩
  intro i j k l hij hkl hne
  apply hy.cross (i:=i.val) (j:=j.val) (k:=k.val) (l:=l.val) hij hkl (by omega) (by omega)
  simpa only [Ne, Prod.mk.injEq, Fin.ext_iff] using hne

end Koch
