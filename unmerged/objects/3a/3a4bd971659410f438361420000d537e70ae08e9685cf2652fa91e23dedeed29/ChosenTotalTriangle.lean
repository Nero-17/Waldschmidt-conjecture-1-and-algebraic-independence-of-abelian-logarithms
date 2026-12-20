import Q484.HeightFull.ChosenTotalProduct
import Q484.SignedFull.DirectPsiExp
namespace Q484.HeightGrid
open Q484.Signed.Direct
variable {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

theorem chosenTotalSums.pow {P : PowerSeries (MvPowerSeries (Fin d) K)}
    {a : MvPowerSeries (Fin d) K} (h : chosenTotalSums P a) (n : ℕ) :
    chosenTotalSums (P^n) (a^n) := by
  induction n with
  | zero => simpa using chosenTotalSums.C (1 : MvPowerSeries (Fin d) K)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

open MvPowerSeries
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

theorem chosenTotalTriangle (f : ℕ × ℕ → K) (hs : Summable f)
    {g : ℕ → K} {a : K} (hr : ∀ i, HasSum (fun j => f (i,j)) (g i))
    (ha : HasSum g a) (hz : ∀ i j, j < i → f (i,j) = 0) :
    HasSum (fun j => ∑ i ∈ Finset.range (j+1), f (i,j)) a := by
  have h : HasSum f a := by
    convert hs.hasSum using 1
    rw [hs.tsum_prod,← ha.tsum_eq]
    exact tsum_congr fun i => (hr i).tsum_eq.symm
  have h' : HasSum (fun ij : ℕ × ℕ => f (ij.2,ij.1)) a := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h
  apply h'.prod_fiberwise
  intro j
  exact hasSum_sum_of_ne_finset_zero (fun i hi => hz i j (by simp at hi; omega))

#print axioms chosenTotalSums.pow
#print axioms chosenTotalTriangle
end Q484.HeightGrid
