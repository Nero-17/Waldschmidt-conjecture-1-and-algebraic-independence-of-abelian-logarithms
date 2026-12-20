import Q484.HeightFull.ChosenTotalDiagonal
namespace Q484.HeightGrid
open Finset.HasAntidiagonal
open scoped Classical
variable {d : ℕ} {K : Type} [NormedField K]

def chosenTotalSums (P : PowerSeries (MvPowerSeries (Fin d) K))
    (a : MvPowerSeries (Fin d) K) : Prop :=
  ∀ k, HasSum (fun h => MvPowerSeries.coeff k (PowerSeries.coeff h P))
    (MvPowerSeries.coeff k a)


end Q484.HeightGrid
