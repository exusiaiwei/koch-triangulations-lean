module
public import Mathlib.Data.Nat.Basic

@[expose] public section
namespace Koch

/-- Side of a chord of the Koch chain. Values on edges of unit length
are irrelevant. -/
def color : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | s+1, i, j =>
    if j ≤ 2^s then !color s i j
    else if 2^s ≤ i then !color s (i-2^s) (j-2^s)
    else true

def inter (i j k l : ℕ) : Prop :=
  (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)

end Koch
