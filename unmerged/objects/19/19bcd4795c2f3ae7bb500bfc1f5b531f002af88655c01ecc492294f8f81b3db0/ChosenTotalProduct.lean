import Q484.HeightFull.ChosenTotalSums
namespace Q484.HeightGrid
open Finset.HasAntidiagonal
open scoped Classical
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
variable {d : ℕ} {K : Type} [NormedField K]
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

theorem chosenTotalConvolution {f g : ℕ → K} {x y : K} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun n => ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2) (x*y) := by
  have : NonarchimedeanRing K :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  exact chosenTotalDiagonal (fun ij => f ij.1 * g ij.2)
    (hf.summable.mul_of_nonarchimedean hg.summable)
    (fun i => hg.mul_left (f i)) (hf.mul_right y)

theorem chosenTotalPair {ι : Type} (s : Finset ι) (f g : ι → ℕ → K) (x y : ι → K)
    (hf : ∀ i, HasSum (f i) (x i)) (hg : ∀ i, HasSum (g i) (y i)) :
    HasSum (fun n : ℕ => ∑ ij ∈ antidiagonal n, ∑ i ∈ s, f i ij.1 * g i ij.2)
      (∑ i ∈ s, x i * y i) := by
  have h := hasSum_sum (s := s) (fun i _ => chosenTotalConvolution (hf i) (hg i))
  convert h using 1
  funext n
  exact Finset.sum_comm

theorem chosenTotalSums.mul (hp : chosenTotalSums P a) (hq : chosenTotalSums Q b) :
    chosenTotalSums (P*Q) (a*b) := by
  have : NonarchimedeanRing K :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  intro k
  simp only [PowerSeries.coeff_mul,map_sum,MvPowerSeries.coeff_mul]
  exact chosenTotalPair (antidiagonal k)
    (fun ij h => MvPowerSeries.coeff ij.1 (PowerSeries.coeff h P))
    (fun ij h => MvPowerSeries.coeff ij.2 (PowerSeries.coeff h Q))
    (fun ij => MvPowerSeries.coeff ij.1 a) (fun ij => MvPowerSeries.coeff ij.2 b)
    (fun ij => hp ij.1) (fun ij => hq ij.2)

#print axioms chosenTotalSums.mul
end Q484.HeightGrid
