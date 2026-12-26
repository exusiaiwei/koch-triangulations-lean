module
public import Koch.Grow
public import Koch.Placement

/-! A local construction realizing the raw convex and concave profiles. -/
@[expose] public section
namespace Koch
open Finset

/-- View the two blocks from their common boundary. -/
def straddle : Forest → Forest → Finset Forest
  | a::l, b::r => grow l (.fork a b) r
  | _, _ => ∅

def combine (b : Bool) (l r : Forest) : Finset Forest :=
  if b then insert (l++r) (straddle l.reverse r) else {l++r}

variable {l r z : Forest} {n : ℕ}

lemma straddle_moves (h : z ∈ straddle l r) :
    Reach (span l) (l.reverse++r) z := by
  cases l with
  | nil => simp [straddle] at h
  | cons a l =>
    cases r with
    | nil => simp [straddle] at h
    | cons b r =>
      have ha := a.len_pos
      have hb := b.len_pos
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, span]
      have h₀ : Move (a.len+span l) (l.reverse ++ a::b::r) (pack l (.fork a b) r) := by
        apply Move.merge <;> rw [span_reverse] <;> omega
      exact Reach.trans (.step (.refl _) h₀)
        (grow_move h (by omega) (by rw [Tree.len]; omega))

lemma untouched (l r : Forest) : l.reverse++r ∉ straddle l r := by
  cases l with
  | nil => simp [straddle]
  | cons a l =>
    cases r with
    | nil => simp [straddle]
    | cons b r =>
      intro h
      have hl := grow_short (c := .fork a b) (l := l) (r := r) h (fork_long a b)
      simp only [List.length_append, List.length_reverse, List.length_cons] at hl
      omega

lemma straddle_weight (l r : Forest) (f : Test) :
    (∑ z ∈ straddle l r, f z.length) = paths l.length r.length f := by
  cases l with
  | nil => simp [straddle, paths]
  | cons a l =>
    cases r with
    | nil => simp [straddle, paths]
    | cons b r => exact grow_weight (fork_long a b) f

lemma combine_moves {b : Bool} (h : z ∈ combine b l r) :
    Reach (span l) (l++r) z := by
  cases b with
  | false =>
    simp only [combine, Bool.false_eq_true, ↓reduceIte, mem_singleton] at h
    rw [h]
    exact .refl _
  | true =>
    simp only [combine, ↓reduceIte, mem_insert] at h
    rcases h with rfl | hz
    · exact .refl _
    · simpa only [span_reverse, List.reverse_reverse] using straddle_moves hz

theorem local_rule : LocalRule combine where
  valid := by
    intro s b l r z hl hr hz
    have h := place hl hr
    cases b with
    | false =>
      simp only [combine, Bool.false_eq_true, ↓reduceIte, mem_singleton] at hz
      rwa [hz]
    | true =>
      apply place_moves h
      rw [← hl.1]
      exact combine_moves hz
  unique := by
    intro s b l r l' r' z hl hr hl' hr' hz hz'
    have h := combine_moves hz
    have h' := combine_moves hz'
    rw [hl.1] at h
    rw [hl'.1] at h'
    exact split_unique (h.origin h' (undo_fixed hl.1 _) (undo_fixed hl'.1 _))
      (hl.1.trans hl'.1.symm)
  weight := by
    intro b l r f
    cases b with
    | false => simp [combine, plus]
    | true =>
      have h : l++r ∉ straddle l.reverse r := by
        simpa only [List.reverse_reverse] using untouched l.reverse r
      simp only [combine, ↓reduceIte, sum_insert h, straddle_weight, List.length_reverse,
        List.length_append, convex]

end Koch
