module
public import Koch.Forests

/-! A move replaces two consecutive trees by their parent. It is allowed
only when the new tree straddles the specified boundary. -/
@[expose] public section
namespace Koch

@[simp] theorem span_append (l r : Forest) : span (l ++ r) = span l + span r := by
  induction l with
  | nil => simp [span]
  | cons t ts ih => simp only [List.cons_append, span, ih, add_assoc]

@[simp] theorem span_reverse (l : Forest) : span l.reverse = span l := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [List.reverse_cons, ih, span, add_comm]

inductive Move (n : ℕ) : Forest → Forest → Prop
  | merge (l r : Forest) (a b : Tree) (hl : span l < n) (hr : n < span l + (a.len+b.len)) :
    Move n (l ++ a :: b :: r) (l ++ Tree.fork a b :: r)

inductive Reach (n : ℕ) : Forest → Forest → Prop
  | refl (a : Forest) : Reach n a a
  | step {a b c : Forest} (h : Reach n a b) (hm : Move n b c) : Reach n a c

end Koch
