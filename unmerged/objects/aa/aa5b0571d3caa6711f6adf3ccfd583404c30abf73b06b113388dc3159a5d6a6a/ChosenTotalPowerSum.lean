import Q484.HeightFull.ChosenTotalPower
import Q484.HeightFull.ChosenTotalSums

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Signed.Direct MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {F K A I J : Type} [Field F] [NormedField K] [CharZero K] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)

theorem chosenTotalPowerSum (P : ChosenTotalSeries I J A F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (c : I → F) (k : Fin d → ℕ) (φ : F →+* K) (z : MarkParam I J → K)
    (b : A → MvPowerSeries (Fin d) K)
    (hx : ∀ j, MvPowerSeries.constantCoeff (b j) = φ (x j))
    (hW : ∀ i j, aeval b (∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map φ (W t j)) =
      MvPowerSeries.pderiv i (b j))
    (a : MvPowerSeries (Fin d) K)
    (hs : chosenTotalSums (PowerSeries.map ((aeval b).toRingHom.comp
      ((MvPolynomial.map (eval₂Hom φ z)).comp (chosenTotalMap c))) P) a) :
    HasSum (fun h => eval₂Hom φ z ((chosenPsiSeries e row col W x (chosenTotalTerms P)
      (chosenTotalCoeff P) chosenTotalIndex k).layer c h))
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) a) := by
  have ha := hs (Finsupp.equivFunOnFinite.symm k)
  simp only [PowerSeries.coeff_map,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at ha
  simp only [chosenTotalPower e row col W x P hp c k φ z b hx hW]
  exact ha
#print axioms chosenTotalPowerSum
end
end Q484.HeightGrid
