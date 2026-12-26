module
public import Koch.Trees
public import Koch.Bridge

@[expose] public section
namespace Koch
def Realized (s : ℕ) (P : Configuration (2^s+1)) : Prop :=
  GeneralPosition P ∧ ∀ (i j k l : Fin (2^s+1)), i < j → k < l → (i,j) ≠ (k,l) →
    (¬Disjoint (openSegment ℝ (P i) (P j)) (openSegment ℝ (P k) (P l)) ↔
      color s i.val j.val = color s k.val l.val ∧ inter i.val j.val k.val l.val)
end Koch
