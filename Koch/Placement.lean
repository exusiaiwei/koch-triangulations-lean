module
public import Koch.Moves

/-! Translating two forests into a larger chain, and merging across its
midpoint while keeping all internal tree chords on the prescribed side. -/
@[expose] public section
namespace Koch

lemma fits_append (A : ℕ → ℕ → Prop) (x : ℕ) (l r : Forest) :
    fits A x (l ++ r) ↔ fits A x l ∧ fits A (x + span l) r := by
  induction l generalizing x with
  | nil => simp [fits, span]
  | cons t ts ih =>
    simp only [List.cons_append, fits, span, ih, add_assoc, and_assoc]

private lemma place_left {s x : ℕ} {b : Bool} {l : Forest}
    (h : fits (side s b) x l) (ht : x + span l ≤ 2^s) :
    fits (side (s+1) (!b)) x l := by
  induction l generalizing x with
  | nil => trivial
  | cons t ts ih =>
    rw [span] at ht
    exact ⟨Tree.flip_left h.1 (by omega), ih h.2 (by omega)⟩

private lemma place_right {s x : ℕ} {b : Bool} {r : Forest}
    (h : fits (side s b) x r) : fits (side (s+1) (!b)) (2^s+x) r := by
  induction r generalizing x with
  | nil => trivial
  | cons t ts ih =>
    rw [fits, Nat.add_assoc]
    exact ⟨Tree.flip_right h.1, ih h.2⟩

theorem place {s : ℕ} {b : Bool} {l r : Forest}
    (hl : Forest.OK s (!b) l) (hr : Forest.OK s (!b) r) :
    Forest.OK (s+1) b (l++r) := by
  constructor
  · rw [span_append, hl.1, hr.1, pow_succ, Nat.mul_two]
  · rw [fits_append, hl.1, zero_add]
    have left := place_left hl.2 (by rw [zero_add, hl.1])
    have right := place_right hr.2
    simpa only [Bool.not_not, add_zero] using And.intro left right

/-- Only the parent chord is new. Its endpoints lie on opposite sides
of the midpoint, so its color is true. -/
theorem place_move {s : ℕ} {x z : Forest}
    (h : Forest.OK (s+1) true x) (t : Move (2^s) x z) :
    Forest.OK (s+1) true z := by
  cases t with
  | merge l r a b hl hr =>
    obtain ⟨hw,hf⟩ := h
    constructor
    · simpa only [span_append, span, Tree.len, add_assoc] using hw
    · rw [fits_append, zero_add] at hf ⊢
      refine ⟨hf.1, ⟨?_, hf.2.1, hf.2.2.1⟩, ?_⟩
      · simp only [side, color, ite_eq_right (not_le_of_gt hr),
          ite_eq_right (not_le_of_gt hl)]
      · rw [Tree.len, ← Nat.add_assoc]
        exact hf.2.2.2

theorem place_moves {s : ℕ} {x z : Forest}
    (h : Forest.OK (s+1) true x) (t : Reach (2^s) x z) :
    Forest.OK (s+1) true z := by
  induction t with
  | refl => exact h
  | step _ hm ih => exact place_move ih hm

end Koch
