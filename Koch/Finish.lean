module
public import Koch.Steps
public import Koch.Envelope
import Mathlib.Tactic.Ring

@[expose] public section
namespace Koch

/-- Two unweighted masses certify a lower bound at every finite
level for the infinite Koch-chain growth rate. -/
def massCheck (t : State) (m e : ℕ) : Bool :=
  decide (m = encode 1 t.u * encode 1 t.l ∧ e = t.eu + t.el)

theorem finish_mass {s m e : ℕ} {t : State} (h : Verified s t) (hc : massCheck t m e = true) :
    m * 2^e ≤ Envelope.lower s := by
  have ha : Admissible one := by
    unfold one
    exact ⟨⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩, by decide⟩
  simp only [massCheck, decide_eq_true_eq, mass_eq] at hc
  rw [hc.1, hc.2, pow_add]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul (h.2.1 one ha) (h.2.2 one ha))
  unfold one
  ring

end Koch
