import Q484.HeightFull.ChosenTotalProduct
namespace Q484.HeightGrid
open MvPolynomial
variable {d : ℕ} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {A F R : Type} [CommRing F] [CommRing R]
theorem chosenTotalSums.eval (φ : R →+* MvPowerSeries (Fin d) K)
    (ι : F →+* R) (W : A → PowerSeries R) (b : A → MvPowerSeries (Fin d) K)
    (hw : ∀ i, chosenTotalSums (PowerSeries.map φ (W i)) (b i)) (p : MvPolynomial A F) :
    chosenTotalSums (PowerSeries.map φ (eval₂Hom (PowerSeries.C.comp ι) W p))
      (eval₂Hom (φ.comp ι) b p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂Hom_C,RingHom.comp_apply,PowerSeries.map_C]
    exact chosenTotalSums.C _
  | add _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X p i h =>
    simp only [map_mul,eval₂Hom_X]
    apply h.mul
    simpa using hw i

#print axioms chosenTotalSums.eval
end Q484.HeightGrid
