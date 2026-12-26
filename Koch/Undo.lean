module
public import Koch.Moves

/-! A forest determines its last move uniquely. Undo the single root
whose interval straddles the boundary. All other roots stay fixed. -/
@[expose] public section
namespace Koch

variable {n : ℕ} {a b c d l r l' r' : Forest}

def chop : Tree → Forest
  | .leaf => [.leaf]
  | .fork u v => [u,v]

def undo : ℕ → Forest → Forest
  | _, [] => []
  | n, t :: ts =>
    if n = 0 then t :: ts
    else if n < t.len then chop t ++ ts
    else t :: undo (n-t.len) ts

lemma undo_zero (a : Forest) : undo 0 a = a := by cases a <;> simp [undo]

lemma undo_append (a b : Forest) (hn : span a ≤ n) :
    undo n (a++b) = a ++ undo (n-span a) b := by
  induction a generalizing n with
  | nil => simp [span]
  | cons t ts ih =>
    rw [span] at hn
    have := t.len_pos
    rw [List.cons_append, List.cons_append, undo, ite_eq_right (by omega),
      ite_eq_right (by omega), ih (by omega), span, Nat.sub_sub]

lemma undo_fixed (hl : span l = n) (r : Forest) : undo n (l++r) = l++r := by
  rw [undo_append l r hl.le, hl, Nat.sub_self, undo_zero]

lemma Move.undo_eq (h : Move n a b) : undo n b = a := by
  cases h with
  | merge l r u v hl hr =>
    rw [undo_append l _ hl.le, undo, ite_eq_right (by omega),
      ite_eq_left (show n-span l < (u.fork v).len by rw [Tree.len]; omega)]
    rfl

lemma Move.len (h : Move n a b) : a.length = b.length+1 := by
  cases h
  simp only [List.length_append, List.length_cons]
  omega

lemma Reach.len (h : Reach n a b) : b.length ≤ a.length := by
  induction h with
  | refl => exact le_rfl
  | step h m ih => have := m.len; omega

lemma Reach.trans (h : Reach n a b) (g : Reach n b c) : Reach n a c := by
  induction g with
  | refl => exact h
  | step _ m ih => exact .step ih m

lemma Reach.start (h : Reach n a b) (he : a.length = b.length) : a = b := by
  cases h with
  | refl => rfl
  | step h m => have := m.len; have := h.len; omega

lemma Reach.unique (h : Reach n a c) (g : Reach n b c) (he : a.length = b.length) : a = b := by
  induction h with
  | refl => exact (g.start he.symm).symm
  | step h m ih =>
    cases g with
    | refl => exact (h.step m).start he
    | step g m' =>
      have eq := m.undo_eq.symm.trans m'.undo_eq
      cases eq
      exact ih g

lemma Reach.fixed (h : Reach n a b) (he : undo n b = b) : a = b := by
  cases h with
  | refl => rfl
  | step h m =>
    have := m.len
    rw [← m.undo_eq, he] at this
    omega

lemma Reach.origin (h : Reach n a c) (g : Reach n b c)
    (ha : undo n a = a) (hb : undo n b = b) : a = b := by
  induction h with
  | refl => exact (g.fixed ha).symm
  | step h m ih =>
    cases g with
    | refl => exact (h.step m).fixed hb
    | step g m' =>
      have eq := m.undo_eq.symm.trans m'.undo_eq
      cases eq
      exact ih g

lemma span_eq_nil (h : span a = 0) : a = [] := by
  cases a with
  | nil => rfl
  | cons t ts => rw [span] at h; have := t.len_pos; omega

lemma split_unique (h : l++r = l'++r') (he : span l = span l') :
    l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    rw [span_eq_nil he.symm] at h ⊢
    exact ⟨rfl, h⟩
  | cons t ts ih =>
    cases l' with
    | nil => rw [span, span] at he; have := t.len_pos; omega
    | cons u us =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, e⟩ := h
      simp only [span, Nat.add_left_cancel_iff] at he
      obtain ⟨rfl, rfl⟩ := ih e he
      exact ⟨rfl, rfl⟩

end Koch
