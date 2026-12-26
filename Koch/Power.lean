module
public import Mathlib.Basic.Real.Basic

/-!
An integer comparison of `(q / den)^(2^s)` against `m * 2^e`.
The pair `(a,b)` denotes the upper bound `a * 2^b / 2^160`. We round up
after every square. The final comparison cancels a common power of two,
so for close exponents only small powers actually need to be evaluated.
-/

@[expose] public section
namespace Koch

def dyadicScale : ℕ := 2^160

/-- Remove low bits from the squared mantissa. The proof uses only the
division inequality and does not rely on the quality of the shift. -/
def upperSquare (z : ℕ × ℕ) : ℕ × ℕ :=
  let w := z.1 * z.1
  let h := w.log2 - 320
  (w / (dyadicScale * 2^h) + 1, z.2 + z.2 + h)

def upperPow (q den : ℕ) : ℕ → ℕ × ℕ
  | 0 => (q * dyadicScale / den + 1, 0)
  | s+1 => upperSquare (upperPow q den s)

/-- Executable comparison. Cancel `2^(min z.2 e)` before evaluating. -/
def powerCheck (m e q den s : ℕ) : Bool :=
  let z := upperPow q den s
  decide (z.1 * 2^(z.2-e) < m * dyadicScale * 2^(e-z.2))

/-- The numerator, used only in proofs. -/
def dyadicTop (z : ℕ × ℕ) : ℕ := z.1 * 2^z.2

private lemma scale_pos : 0 < dyadicScale := Nat.two_pow_pos 160

private lemma div_up (x y : ℕ) (hy : 0 < y) : x ≤ (x/y+1)*y := by
  rw [Nat.add_mul, Nat.one_mul]
  exact (Nat.lt_div_mul_add hy).le

private lemma reorder (a b c d : ℕ) : a*(b*c)*d = a*(d*c)*b := by ac_rfl

lemma upperSquare_sound (z : ℕ × ℕ) :
    dyadicTop z ^ 2 ≤ dyadicTop (upperSquare z) * dyadicScale := by
  let h := (z.1*z.1).log2 - 320
  let b := dyadicScale * 2^h
  have hb : 0 < b := Nat.mul_pos scale_pos (Nat.two_pow_pos h)
  calc
    dyadicTop z ^ 2 = z.1*z.1 * 2^(z.2+z.2) := by
      unfold dyadicTop
      rw [pow_add, sq]
      ac_rfl
    _ ≤ (z.1*z.1/b+1)*b * 2^(z.2+z.2) :=
      Nat.mul_le_mul_right _ (div_up _ _ hb)
    _ = (z.1*z.1/b+1) * 2^(z.2+z.2+h) * dyadicScale := by
      rw [pow_add _ _ h]
      exact reorder _ dyadicScale (2^h) _
    _ = _ := rfl

lemma upperPow_sound (q den s : ℕ) (hd : 0 < den) :
    ((q:ℝ) / den) ^ (2^s) * dyadicScale ≤ (dyadicTop (upperPow q den s) : ℝ) := by
  have hs : (0:ℝ) < dyadicScale := Nat.cast_pos.mpr scale_pos
  induction s with
  | zero =>
    rw [pow_zero, pow_one, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hd)]
    have h : q * dyadicScale ≤ dyadicTop (upperPow q den 0) * den := by
      simp only [upperPow, dyadicTop, pow_zero, Nat.mul_one]
      exact div_up _ _ hd
    exact_mod_cast h
  | succ s ih =>
    rw [pow_succ 2, pow_mul]
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc, ← sq, ← mul_pow]
    have hq : (0:ℝ) ≤ (q:ℝ) / den := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq _) hs.le) ih 2).trans ?_
    rw [upperPow]
    exact_mod_cast upperSquare_sound (upperPow q den s)

lemma powerCheck_sound {m e q den s : ℕ} (h : powerCheck m e q den s = true) :
    dyadicTop (upperPow q den s) < m * 2^e * dyadicScale := by
  let z := upperPow q den s
  have ht : z.1 * 2^(z.2-e) < m * dyadicScale * 2^(e-z.2) := of_decide_eq_true h
  have h' := Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos (min z.2 e))
  rw [Nat.mul_assoc, Nat.mul_assoc (m * dyadicScale), ← pow_add, ← pow_add,
    Nat.sub_add_min_cancel, Nat.min_comm, Nat.sub_add_min_cancel] at h'
  rw [Nat.mul_right_comm m]
  exact h'

/-- Turn the result of the executable natural-number comparison into a lower bound. -/
theorem power_lower_bound {m e q den s : ℕ} {X : ℝ}
    (hd : 0 < den) (hx : 0 ≤ X)
    (hw : (m:ℝ) * 2^e ≤ X ^ (2^s))
    (hc : powerCheck m e q den s = true) : (q:ℝ) / den < X := by
  have h : (dyadicTop (upperPow q den s) : ℝ) < (m:ℝ) * 2^e * dyadicScale := by
    exact_mod_cast powerCheck_sound hc
  have hh := (upperPow_sound q den s hd).trans_lt h
  have hpow := lt_of_mul_lt_mul_right hh (Nat.cast_nonneg _)
  exact lt_of_not_ge fun hge => (hpow.trans_le hw).not_ge (pow_le_pow_left₀ hx hge _)

end Koch
