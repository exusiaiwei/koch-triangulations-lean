module
public import Koch.Packing
public import Koch.Order

/-!
Verified rounding and grid doubling for nonnegative profiles.
-/
@[expose] public section
namespace Koch

/-- Twice the profile projected onto the even sites. A weight at an
odd site contributes once to each of the two neighbouring even sites.
The carry is the contribution of the preceding odd site. -/
def thin : ℕ → List ℕ → List ℕ
  | carry, [] => [carry]
  | carry, [x] => [carry + 2*x]
  | carry, x :: y :: xs => (carry + 2*x + y) :: thin y xs

/-- Compare the retained prefix entry by entry. Dropping the rest is safe. -/
def cutCheck (k : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (k*x ≤ y) && cutCheck k xs ys

def stride (double : Bool) (d : ℕ) := if double then 2*d else d
def shrink (double : Bool) (y : List ℕ) := if double then thin 0 y else y
def cost (double : Bool) : ℕ := if double then 1 else 0

lemma cutCheck_le (k : ℕ) (q y : List ℕ) (f : Test)
    (hc : cutCheck k q y = true) : k * act q f ≤ act y f := by
  induction q generalizing y f with
  | nil => simp [act]
  | cons x xs ih =>
    cases y with
    | nil => simp [cutCheck] at hc
    | cons z zs =>
      simp only [cutCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [act, act, Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hc.1) (ih _ _ hc.2)

lemma thin_le (carry : ℕ) (y : List ℕ) {f : Test} (hf : Nice f) :
    act (thin carry y) (fun i => f (2*i)) ≤ carry*f 0 + 2*act y f := by
  induction carry, y using thin.induct generalizing f with
  | case1 carry => simp [thin, act]
  | case2 carry x => simp [thin, act, Nat.add_mul, Nat.mul_assoc]
  | case3 carry x y xs ih =>
    have hg : Nice (fun i => f (i+2)) :=
      ⟨fun _ _ h => hf.1 (Nat.add_le_add_right h _), fun i => hf.2 (i+2)⟩
    rw [thin, act, act, act]
    refine (Nat.add_le_add_left (ih hg) _).trans ?_
    have h := Nat.mul_le_mul_left y (hf.2 0)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul, Nat.mul_add,
      ← Nat.mul_assoc, Nat.mul_comm y 2, show ∀ n : ℕ, n+1+1=n+2 from fun _ => rfl] at h ⊢
    omega

lemma shrink_le (q y : List ℕ) (r d : ℕ) (double : Bool) {f : Test} (hf : Nice f)
    (hc : cutCheck (2^r) q (shrink double y) = true) :
    2^r * act q (fun i => f (stride double d * i)) ≤
      2^(cost double) * act y (fun i => f (d*i)) := by
  refine (cutCheck_le _ _ _ _ hc).trans ?_
  cases double with
  | false => simp [stride, shrink, cost]
  | true =>
    have h := thin_le 0 y (nice_stride hf d)
    simpa only [stride, shrink, cost, ite_true, pow_one, Nat.zero_mul, Nat.zero_add,
      Nat.mul_left_comm d 2, Nat.mul_assoc] using h

end Koch
