import Q484.HeightFull.ChosenTotalDiagonal
namespace Q484.HeightGrid
open Finset.HasAntidiagonal
open scoped Classical
variable {d : ℕ} {K : Type} [NormedField K]

def chosenTotalSums (P : PowerSeries (MvPowerSeries (Fin d) K))
    (a : MvPowerSeries (Fin d) K) : Prop :=
  ∀ k, HasSum (fun h => MvPowerSeries.coeff k (PowerSeries.coeff h P))
    (MvPowerSeries.coeff k a)

variable {P Q : PowerSeries (MvPowerSeries (Fin d) K)} {a b : MvPowerSeries (Fin d) K}

theorem chosenTotalSums.add (hp : chosenTotalSums P a) (hq : chosenTotalSums Q b) :
    chosenTotalSums (P+Q) (a+b) := by
  intro k
  simpa only [map_add] using (hp k).add (hq k)

theorem chosenTotalSums.C (a : MvPowerSeries (Fin d) K) :
    chosenTotalSums (PowerSeries.C a) a := by
  intro k
  simpa using hasSum_single
    (f := fun h => MvPowerSeries.coeff k (PowerSeries.coeff h (PowerSeries.C a))) 0
    (fun n hn => by simp [PowerSeries.coeff_C,hn])

variable [CompleteSpace K] [IsUltrametricDist K]

theorem chosenTotalSums.mul (hp : chosenTotalSums P a) (hq : chosenTotalSums Q b) :
    chosenTotalSums (P*Q) (a*b) := by
  have : NonarchimedeanRing K :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  intro k
  simp only [PowerSeries.coeff_mul,map_sum,MvPowerSeries.coeff_mul]
  conv =>
    arg 1
    intro h
    rw [Finset.sum_comm]
  apply hasSum_sum
  intro ij _
  exact chosenTotalDiagonal _ ((hp ij.1).summable.mul_of_nonarchimedean (hq ij.2).summable)
    (fun i => (hq ij.2).mul_left _) ((hp ij.1).mul_right _)

#print axioms chosenTotalSums.mul
end Q484.HeightGrid
