module
public import Koch

public section
namespace Triangulations
open Filter
open scoped ENNReal

theorem lower_bound : (90830965892 : ℝ≥0∞) / 10000000000 < Koch.growth :=
  Koch.c111_lower

theorem constructions :
    ∀ᶠ n in atTop, ∃ P : Koch.Configuration n, Koch.GeneralPosition P ∧
      90830965892^n < 10000000000^n * Koch.tr P :=
  Koch.all_large_sizes

end Triangulations
