module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Fintype.Powerset

/-!
Independent statement for the comparator. This file is not imported by the
proof. The two intentionally unproved statements are the challenge holes.
-/
@[expose] public section
noncomputable section
namespace Koch
open Filter
open scoped ENNReal

/-- A point of the real coordinate plane. -/
abbrev Point := ℝ × ℝ
/-- A placement of n labels in the plane. General position requires distinct points. -/
abbrev Configuration (n : ℕ) := Fin n → Point
/-- A finite set of pairs of vertex labels. The graph predicate orders each pair. -/
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

variable {n : ℕ}

/-- Twice the signed area of a triangle. -/
def orient (p q r : Point) : ℝ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

/-- The placement is injective and no three distinct labels give collinear points. -/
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

/-- A plane straight-line graph maximal under inclusion of its edge set on this placement. -/
def Triangulation (P : Configuration n) (G : Edges n) : Prop :=
  PlaneGraph P G ∧ ∀ H : Edges n, PlaneGraph P H → G ⊆ H → H = G

/-- The number of distinct maximal crossing-free edge sets on this fixed placement. -/
def tr (P : Configuration n) : ℕ := by
  classical
  exact (Finset.univ.filter (Triangulation P)).card

/-- All counts realized by general-position placements of n points. -/
def trCounts (n : ℕ) : Set ℕ :=
  {t | ∃ P : Configuration n, GeneralPosition P ∧ tr P = t}

/-- The largest such count. The set is nonempty and bounded by the number of edge sets. -/
def trMax (n : ℕ) : ℕ := sSup (trCounts n)

/-- The nth root of a count for positive n. The choice at zero does not affect a limsup at infinity. -/
def rootCount (n t : ℕ) : ℝ := (t:ℝ) ^ ((1:ℝ) / n)
/-- The nth root of the maximum triangulation count at size n, for positive n. -/
def maxRoot (n : ℕ) : ℝ := rootCount n (trMax n)
/-- The limsup of the maximum counts after taking nth roots, allowing infinity. -/
def growth : ℝ≥0∞ := limsup (fun n => ENNReal.ofReal (maxRoot n)) atTop

end Koch

namespace Triangulations
open Filter
open scoped ENNReal

/-- The exponential growth constant in problem 111a is strictly greater than 9.0830965892. -/
theorem lower_bound : (90830965892 : ℝ≥0∞) / 10000000000 < Koch.growth := by
  sorry

/-- For every sufficiently large n there exists a placement with more than 9.0830965892^n triangulations. Clearing the denominator gives an integer inequality. -/
theorem constructions :
    ∀ᶠ n in atTop, ∃ P : Koch.Configuration n, Koch.GeneralPosition P ∧
      90830965892^n < 10000000000^n * Koch.tr P := by
  sorry

end Triangulations
