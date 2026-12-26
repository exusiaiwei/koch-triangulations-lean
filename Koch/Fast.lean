module
public import Koch.Steps
import Mathlib.Tactic.Ring

/-! Block evaluation of the same integer identities. Each pass groups
adjacent digits in pairs before evaluating at the squared radix. -/
@[expose] public section
namespace Koch

def group (B : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: xs => (x+B*y) :: group B xs

lemma encode_group (B : ℕ) (a : List ℕ) :
    encode (B*B) (group B a) = encode B a := by
  induction a using group.induct with
  | case1 => rfl
  | case2 x => simp [group, encode]
  | case3 x y xs ih => rw [group, encode, ih, encode, encode]; ring

def packFast : ℕ → ℕ → List ℕ → ℕ
  | 0, B, a => encode B a
  | k+1, B, a => packFast k (B*B) (group B a)

lemma packFast_eq (k B : ℕ) (a : List ℕ) :
    packFast k B a = encode B a := by
  induction k generalizing a B with
  | zero => rfl
  | succ k ih => rw [packFast, ih, encode_group]

lemma encode_snoc (B x : ℕ) (a : List ℕ) :
    encode B (a ++ [x]) = encode B a + x*B^a.length := by
  induction a with
  | nil => simp [encode]
  | cons y ys ih =>
    rw [List.cons_append, encode, ih, encode, List.length_cons, pow_succ]
    ring

lemma back_reverse (B : ℕ) (a : List ℕ) :
    B * encode B a.reverse = backward B a.length a := by
  induction a with
  | nil => simp [encode, backward]
  | cons x xs ih =>
    rw [List.reverse_cons, encode_snoc, mul_add, ih, List.length_cons, backward,
      Nat.add_sub_cancel, List.length_reverse, pow_succ]
    ring

def quick (B : ℕ) (t t' : State) (b : Bool) (ru rl : ℕ) (u l : List ℕ) : Bool :=
  let v := (encode 1 t.l)^2
  let z := packFast 7 B t.l
  let g := autoPack B t.l.length (z * (B * packFast 7 B t.l.reverse))
  decide (1 < B ∧ v < B ∧ 2*t.d*((2*t.l.length+1)*v) < B ∧
    encode 1 u + (t.d-1)*(v+v) < B ∧
    (B-1)*(packFast 7 B u + (t.d-1)*(g+z^2)) + 2*t.d*g = 2*t.d*B*z^2) &&
  decide ((encode 1 t.u)^2 < B ∧ encode 1 l < B ∧
    (packFast 7 B t.u)^2 = packFast 7 B l) &&
  cutCheck (2^ru) t'.u (shrink b u) &&
  cutCheck (2^rl) t'.l (shrink b l) &&
  decide (t'.d = stride b t.d ∧
    t'.eu + (cost b+1) = 2*t.el + ru ∧
    t'.el + (cost b+0) = 2*t.eu + rl)

theorem advance_fast {s B : ℕ} {t t' : State} {b : Bool} {ru rl : ℕ} {u l : List ℕ}
    (h : Verified s t) (hc : quick B t t' b ru rl u l = true) :
    Verified (s+1) t' := by
  apply advance (B := B) (double := b) (ru := ru) (rl := rl) (yu := u) (yl := l) h
  simp only [quick, packFast_eq, back_reverse] at hc
  exact hc

end Koch
