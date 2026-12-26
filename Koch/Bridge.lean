module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
Problem 111a. General position is expressed by the signed area of each
triple of distinct points. The maximum over point sets is attained, since
there are finitely many possible edge sets for a given size.
-/

@[expose] public section
noncomputable section
namespace Koch
open Filter Topology

abbrev Point := ℝ × ℝ
abbrev Configuration (n : ℕ) := Fin n → Point
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

variable {n : ℕ}

/-- Twice the signed area of a triangle. -/
def orient (p q r : Point) : ℝ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def GeneralPosition (P : Configuration n) : Prop :=
  Function.Injective P ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    orient (P i) (P j) (P k) ≠ 0

/-- Each undirected edge is stored once, with smaller label first.
In general position, disjoint open segments allow shared endpoints and
exclude all crossings. -/
def PlaneGraph (P : Configuration n) (G : Edges n) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f →
    Disjoint (openSegment ℝ (P e.1) (P e.2)) (openSegment ℝ (P f.1) (P f.2))

def Triangulation (P : Configuration n) (G : Edges n) : Prop :=
  PlaneGraph P G ∧ ∀ H : Edges n, PlaneGraph P H → G ⊆ H → H = G

def tr (P : Configuration n) : ℕ := by
  classical
  exact (Finset.univ.filter (Triangulation P)).card

lemma tr_bound (P : Configuration n) : tr P ≤ 2^(n*n) := by
  classical
  simpa only [tr, Edges, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter (Triangulation P))

def trCounts (n : ℕ) : Set ℕ :=
  {t | ∃ P : Configuration n, GeneralPosition P ∧ tr P = t}

def trMax (n : ℕ) : ℕ := sSup (trCounts n)

lemma trCounts_bounded (n : ℕ) : BddAbove (trCounts n) := by
  refine ⟨2^(n*n), ?_⟩
  rintro _ ⟨P, _, rfl⟩
  exact tr_bound P

/-- The points (i,i²) give an admissible configuration of every size. -/
lemma trCounts_nonempty (n : ℕ) : (trCounts n).Nonempty := by
  let x : Fin n → ℝ := fun i => i.val
  have hx : Function.Injective x := Nat.cast_injective.comp Fin.val_injective
  let P : Configuration n := fun i => (x i, x i ^ 2)
  refine ⟨tr P, P, ⟨?_, ?_⟩, rfl⟩
  · intro i j h
    exact hx (congrArg Prod.fst h)
  · intro i j k hij hjk hik
    have h : orient (P i) (P j) (P k) = (x j-x i)*(x k-x i)*(x k-x j) := by
      unfold orient P
      dsimp only
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx.ne hij.symm))
      (sub_ne_zero.mpr (hx.ne hik.symm))) (sub_ne_zero.mpr (hx.ne hjk.symm))

lemma trMax_mem (n : ℕ) : trMax n ∈ trCounts n :=
  Nat.sSup_mem (trCounts_nonempty n) (trCounts_bounded n)

lemma trMax_bound (n : ℕ) : trMax n ≤ 2^(n*n) := by
  obtain ⟨P, _, hP⟩ := trMax_mem n
  exact hP ▸ tr_bound P

lemma tr_le_trMax {P : Configuration n} (hp : GeneralPosition P) : tr P ≤ trMax n :=
  le_csSup (trCounts_bounded n) ⟨P, hp, rfl⟩

/-- The value at zero is irrelevant to all limits below. -/
def rootCount (n t : ℕ) : ℝ := (t:ℝ) ^ ((1:ℝ) / n)
def maxRoot (n : ℕ) : ℝ := rootCount n (trMax n)
def C111 : ℝ := limsup maxRoot atTop

/-- Used only by the optional real-valued corollary. -/
def FiniteGrowth : Prop := ∃ B : ℝ, ∀ᶠ n in atTop, maxRoot n ≤ B

lemma FiniteGrowth.bounded (hb : FiniteGrowth) : IsBoundedUnder (· ≤ ·) atTop maxRoot := by
  obtain ⟨_, h⟩ := hb
  exact isBoundedUnder_of_eventually_le h

theorem C111_nonneg (hb : FiniteGrowth) : 0 ≤ C111 := by
  apply le_limsup_of_le hb.bounded
  intro b h
  obtain ⟨n, hn⟩ := h.exists
  exact (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hn

end Koch
