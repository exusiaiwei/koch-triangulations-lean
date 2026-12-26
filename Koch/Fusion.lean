module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
The variable of a profile counts visible edges, i.e. we reverse the
triangulation polynomial. We work with its action on arbitrary test functions.
This keeps the proofs finite and avoids any use of infinite series.
-/
@[expose] public section
namespace Koch
open Finset

abbrev Test := ℕ → ℕ
abbrev Profile := Test → ℕ

/-- Pair of concave chains in Rutschmann–Wettstein, after Lemma 24.
Here i and j are their l-1 and r-1. -/
def paths (a b : ℕ) (f : Test) : ℕ :=
  ∑ i ∈ range a, ∑ j ∈ range b, (i+j).choose i * f (a+b-1-i-j)

def convex (a b : ℕ) (f : Test) : ℕ := f (a+b) + paths a b f

lemma paths_step (a b : ℕ) (f : Test) :
    paths (a+1) (b+1) f = f (a+b+1) + paths a (b+1) f + paths (a+1) b f := by
  let c (i j : ℕ) := (i+j).choose i * f (a+b+1-i-j)
  let d (i j : ℕ) := (i+j).choose i * f (a+b-i-j)
  have hc : paths (a+1) (b+1) f = ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), c i j := by
    unfold paths c
    rw [show a+1+(b+1)-1 = a+b+1 by omega]
  have hd : paths a (b+1) f = ∑ i ∈ range a, ∑ j ∈ range (b+1), d i j := by
    unfold paths d
    rw [show a+(b+1)-1 = a+b by omega]
  have he : paths (a+1) b f = ∑ i ∈ range (a+1), ∑ j ∈ range b, d i j := by
    unfold paths d
    rw [show a+1+b-1 = a+b by omega]
  have step (i j : ℕ) : c (i+1) (j+1) = d i (j+1) + d (i+1) j := by
    unfold c d
    rw [show i+1+(j+1) = (i+(j+1))+1 by omega, Nat.choose_succ_succ,
      show i+1+j = i+(j+1) by omega, add_mul,
      show a+b+1-(i+1)-(j+1) = a+b-i-(j+1) by omega,
      show a+b-(i+1)-j = a+b-i-(j+1) by omega]
  have left (i : ℕ) : c (i+1) 0 = d i 0 := by simp [c, d]
  have right (j : ℕ) : c 0 (j+1) = d 0 j := by simp [c, d]
  rw [hc, hd, he, sum_range_succ', sum_range_succ' (fun i => ∑ j ∈ range b, d i j)]
  simp only [sum_range_succ' _ b, step, left, right, sum_add_distrib]
  have h : c 0 0 = f (a+b+1) := by simp [c]
  rw [h]
  ac_rfl

lemma convex_step (a b : ℕ) (f : Test) :
    convex (a+1) (b+1) f + f (a+b+1) =
      convex a (b+1) f + convex (a+1) b f + f (a+b+2) := by
  unfold convex
  rw [paths_step, show a+1+(b+1) = a+b+2 by omega, show a+1+b = a+b+1 by omega,
    show a+(b+1) = a+b+1 by omega]
  ac_rfl

/-- Action of the monomial (1+t)^a. -/
def shift : ℕ → Profile
  | 0, f => f 0
  | a+1, f => shift a (fun i => f i + f (i+1))

lemma expand (a : ℕ) (f : Test) : shift (a+1) f = shift a (fun i => f i + f (i+1)) := rfl

lemma shift_add (a : ℕ) (f g : Test) :
    shift a (fun i => f i + g i) = shift a f + shift a g := by
  induction a generalizing f g with
  | zero => rfl
  | succ a ih =>
    simp only [shift]
    rw [← ih]
    congr 1
    funext i
    ac_rfl

lemma shift_succ (a : ℕ) (f : Test) :
    shift (a+1) f = shift a f + shift a (fun i => f (i+1)) :=
  shift_add a _ _

lemma shift_sum (a b : ℕ) (f : Test) :
    shift a (fun i => shift b (fun j => f (i+j))) = shift (a+b) f := by
  induction a generalizing f with
  | zero => simp [shift]
  | succ a ih =>
    rw [shift, show a+1+b = (a+b)+1 by omega, expand (a+b), ← ih]
    simp only [shift_add, Nat.succ_add]

def gap (i j : ℕ) := i-j + (j-i)

/-- Product of two interval characters. Each output index occurs once. -/
def fusion (i j : ℕ) (f : Test) : ℕ :=
  ∑ k ∈ range (2 * min i j + 1), f (gap i j + k)

lemma fusion_step (i j : ℕ) (f : Test) :
    fusion (i+1) (j+1) f = fusion i j f + (f (i+j+1) + f (i+j+2)) := by
  unfold fusion gap
  rw [show 2*min (i+1) (j+1)+1 = 2*min i j+1+1+1 by omega,
    show i+1-(j+1) = i-j by omega, show j+1-(i+1) = j-i by omega,
    sum_range_succ, sum_range_succ,
    show i-j+(j-i)+(2*min i j+1+1) = i+j+2 by omega,
    show i-j+(j-i)+(2*min i j+1) = i+j+1 by omega, add_assoc]

/-- Bilinear extensions of two operations on monomials. -/
def join (K : ℕ → ℕ → Profile) (p q : Profile) (f : Test) :=
  p (fun i => q (fun j => K i j f))

def plus (i j : ℕ) (f : Test) := f (i+j)

lemma shifted_step (a b : ℕ) (f : Test) :
    join fusion (shift (a+1)) (shift (b+1)) f + shift (a+b+1) f =
      join fusion (shift a) (shift (b+1)) f +
      join fusion (shift (a+1)) (shift b) f + shift (a+b+2) f := by
  unfold join
  rw [shift_succ (a+b+1) f, expand (a+b) (fun i => f (i+1)), ← shift_sum a b]
  simp only [expand a, expand b, shift_add, fusion_step, Nat.add_succ, Nat.succ_add]
  ac_rfl

/-- After x ↦ 1+t, the RW convex operation is the interval product. -/
theorem fusion_identity (a b : ℕ) (f : Test) :
    convex a b (fun k => shift k f) = join fusion (shift a) (shift b) f := by
  induction a generalizing b with
  | zero => simp [convex, paths, join, shift, fusion, gap]
  | succ a ih =>
    induction b with
    | zero => simp [convex, paths, join, shift, fusion, gap]
    | succ b jh =>
      apply Nat.add_right_cancel (m := shift (a+b+1) f)
      rw [convex_step, shifted_step, ih, jh]

end Koch
