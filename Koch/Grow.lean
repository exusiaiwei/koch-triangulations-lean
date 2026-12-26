module
public import Koch.Undo
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Grow a root across the boundary by taking the next tree on either
side. The left list is kept in reverse order. -/
@[expose] public section
namespace Koch
open Finset

def pack (l : Forest) (c : Tree) (r : Forest) : Forest := l.reverse ++ c :: r

def grow : Forest → Tree → Forest → Finset Forest
  | [], c, [] => {pack [] c []}
  | a::l, c, [] => insert (pack (a::l) c []) (grow l (.fork a c) [])
  | [], c, b::r => insert (pack [] c (b::r)) (grow [] (.fork c b) r)
  | a::l, c, b::r => insert (pack (a::l) c (b::r))
      (grow l (.fork a c) (b::r) ∪ grow (a::l) (.fork c b) r)
termination_by l _ r => l.length + r.length
decreasing_by all_goals simp only [List.length_cons]; omega


variable {l r z : Forest} {n : ℕ} {a b c : Tree}

@[simp] lemma pack_length (l : Forest) (c : Tree) (r : Forest) :
    (pack l c r).length = l.length + (r.length+1) := by simp [pack]

lemma merge_left (hl : span (a::l) < n) (hr : n < span (a::l) + c.len) :
    Move n (pack (a::l) c r) (pack l (.fork a c) r) := by
  simp only [pack, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [span] at hl hr
  apply Move.merge
  · rw [span_reverse]; omega
  · rw [span_reverse]; omega

lemma merge_right (hl : span l < n) (hr : n < span l + c.len) :
    Move n (pack l c (b::r)) (pack l (.fork c b) r) := by
  apply Move.merge
  · rwa [span_reverse]
  · rw [span_reverse]; omega

theorem grow_move (h : z ∈ grow l c r) (hl : span l < n) (hr : n < span l + c.len) :
    Reach n (pack l c r) z := by
  induction l, c, r using grow.induct with
  | case1 c =>
    rw [grow, mem_singleton] at h
    exact h ▸ Reach.refl _
  | case2 a l c ih =>
    rw [grow, mem_insert] at h
    rcases h with rfl | h
    · exact .refl _
    · apply Reach.trans (.step (.refl _) (merge_left hl hr))
      rw [span] at hl hr
      exact ih h (by omega) (by rw [Tree.len]; omega)
  | case3 c b r ih =>
    rw [grow, mem_insert] at h
    rcases h with rfl | h
    · exact .refl _
    · apply Reach.trans (.step (.refl _) (merge_right hl hr))
      exact ih h hl (by rw [Tree.len]; omega)
  | case4 a l c b r ih jh =>
    rw [grow, mem_insert, mem_union] at h
    rcases h with rfl | h | h
    · exact .refl _
    · apply Reach.trans (.step (.refl _) (merge_left hl hr))
      rw [span] at hl hr
      exact ih h (by omega) (by rw [Tree.len]; omega)
    · apply Reach.trans (.step (.refl _) (merge_right hl hr))
      exact jh h hl (by rw [Tree.len]; omega)

lemma grow_short (h : z ∈ grow l c r) (hc : 1 < c.len) :
    z.length ≤ l.length + (r.length+1) := by
  rw [← pack_length l c r]
  exact (grow_move h (show span l < span l+1 by omega) (by omega)).len

lemma fork_long (a b : Tree) : 1 < (a.fork b).len := by
  rw [Tree.len]
  have := a.len_pos
  have := b.len_pos
  omega

lemma left_fresh : pack (a::l) c r ∉ grow l (.fork a c) r := by
  intro h
  have he := grow_short h (fork_long a c)
  rw [pack_length, List.length_cons] at he
  omega

lemma right_fresh : pack l c (b::r) ∉ grow l (.fork c b) r := by
  intro h
  have he := grow_short h (fork_long c b)
  rw [pack_length, List.length_cons] at he
  omega

lemma branches (hc : 1 < c.len) :
    Disjoint (grow l (.fork a c) (b::r)) (grow (a::l) (.fork c b) r) := by
  apply disjoint_left.mpr
  intro z hz hz'
  let n := span (a::l) + 1
  have hu := grow_move hz (n := n) (by unfold n; rw [span]; omega)
    (by unfold n; rw [span, Tree.len]; omega)
  have hv := grow_move hz' (n := n) (by unfold n; omega) (by unfold n; rw [Tree.len]; omega)
  have he := hu.unique hv (by simp only [pack_length, List.length_cons]; omega)
  simp only [pack, List.reverse_cons, List.append_assoc, List.singleton_append,
    List.append_cancel_left_eq, List.cons.injEq] at he
  have ha := congrArg Tree.len he.1
  rw [Tree.len] at ha
  omega

theorem grow_weight (hc : 1 < c.len) (f : Test) :
    (∑ z ∈ grow l c r, f z.length) = paths (l.length+1) (r.length+1) f := by
  induction l, c, r using grow.induct with
  | case1 c =>
    rw [grow, sum_singleton, paths_step]
    simp [pack_length, paths]
  | case2 a l c ih =>
    rw [grow, sum_insert left_fresh, paths_step, ih (fork_long _ _)]
    simp only [pack_length, List.length_cons, List.length_nil]
    rw [show paths (l.length+1+1) 0 f = 0 by simp [paths], add_zero]
  | case3 c b r ih =>
    rw [grow, sum_insert right_fresh, paths_step, ih (fork_long _ _)]
    simp only [pack_length, List.length_cons, List.length_nil]
    rw [show paths 0 (r.length+1+1) f = 0 by simp [paths], add_zero]
    rw [add_assoc 0]
  | case4 a l c b r ih jh =>
    rw [grow, sum_insert (by simp only [mem_union]; exact not_or.mpr ⟨left_fresh, right_fresh⟩),
      sum_union (branches hc), paths_step, ih (fork_long _ _), jh (fork_long _ _)]
    simp only [pack_length, List.length_cons, add_assoc]

end Koch
