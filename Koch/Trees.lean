module
public import Koch.Color
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Koch

/-- An ordered full binary tree. Its leaves represent unit edges. -/
inductive Tree where
  | leaf
  | fork (l r : Tree)
  deriving DecidableEq

namespace Tree

def len : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.len + r.len

lemma len_pos (t : Tree) : 0 < t.len := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | fork l r hl hr => rw [len]; omega

/-- The non-leaf intervals are chords allowed by A, starting at x. -/
def Fits (A : ℕ → ℕ → Prop) : ℕ → Tree → Prop
  | _, .leaf => True
  | x, .fork l r =>
    A x (x + (l.len + r.len)) ∧ l.Fits A x ∧ r.Fits A (x + l.len)

end Tree

def side (s : ℕ) (b : Bool) : ℕ → ℕ → Prop := fun i j => color s i j = b

end Koch

namespace Koch
namespace Tree
variable {A C : ℕ → ℕ → Prop} {x s : ℕ} {b : Bool} {t : Tree}

/-- Place a tree inside a translated block with the same allowable chords. -/
theorem move (d : ℕ) (h : t.Fits A x)
    (hc : ∀ i j, x ≤ i → i < j → j ≤ x+t.len → A i j → C (d+i) (d+j)) :
    t.Fits C (d+x) := by
  induction t generalizing x with
  | leaf => trivial
  | fork l r il ir =>
    rw [Fits] at h ⊢
    rw [len] at hc
    have := l.len_pos
    have := r.len_pos
    rw [Nat.add_assoc d x, Nat.add_assoc d x]
    exact ⟨hc x _ le_rfl (by omega) le_rfl h.1,
      il h.2.1 (fun i j hi hij hj => hc i j hi hij (by omega)),
      ir h.2.2 (fun i j hi hij hj => hc i j (by omega) hij (by omega))⟩

theorem flip_left (h : t.Fits (side s b) x) (ht : x+t.len ≤ 2^s) :
    t.Fits (side (s+1) (!b)) x := by
  rw [← Nat.zero_add x]
  apply move 0 h
  intro i j _ _ hj ha
  simp only [side, Nat.zero_add, color, ite_eq_left (hj.trans ht)]
  exact congrArg Bool.not ha

theorem flip_right (h : t.Fits (side s b) x) :
    t.Fits (side (s+1) (!b)) (2^s+x) := by
  apply move (2^s) h
  intro i j _ hij _ ha
  simp only [side, color, ite_eq_right (show ¬ 2^s+j ≤ 2^s by omega),
    ite_eq_left (show 2^s ≤ 2^s+i by omega), Nat.add_sub_cancel_left]
  exact congrArg Bool.not ha

theorem fits_left (h : t.Fits (side s b) 0) (ht : t.len = 2^s) :
    t.Fits (side (s+1) (!b)) 0 := flip_left h (by omega)

theorem fits_right (h : t.Fits (side s b) 0) (_ht : t.len = 2^s) :
    t.Fits (side (s+1) (!b)) (2^s) := flip_right h

end Tree
end Koch
