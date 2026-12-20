import Q484.HeightFull.ChosenTotalExtract
import Q484.SignedFull.DirectJetPower

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Signed.Direct MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
variable {F K A I J : Type} [Field F] [Field K] [CharZero K] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Nonempty (MarkParam I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)

theorem chosenTotalPower (P : ChosenTotalSeries I J A F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (c : I → F) (k : Fin d → ℕ) (φ : F →+* K) (z : MarkParam I J → K)
    (b : A → MvPowerSeries (Fin d) K)
    (hx : ∀ j, MvPowerSeries.constantCoeff (b j) = φ (x j))
    (hW : ∀ i j, aeval b (∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map φ (W t j)) =
      MvPowerSeries.pderiv i (b j)) (h : ℕ) :
    let ψ := eval₂Hom φ z
    ψ ((chosenPsiSeries e row col W x (chosenTotalTerms P) (chosenTotalCoeff P)
      chosenTotalIndex k).layer c h) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (aeval b (MvPolynomial.map ψ (chosenTotalMap c (PowerSeries.coeff h P)))) := by
  intro ψ
  rw [chosenTotalExtract e row col W x P hp c k φ z h]
  let D := fun i j => ∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map φ (W t j)
  let Q := MvPolynomial.map ψ (chosenTotalMap c (PowerSeries.coeff h P))
  rw [mixedJetPoly_power D (fun _ : Unit => Q) b hW () k]
  have he : (fun j => MvPowerSeries.constantCoeff (b j)) = φ ∘ x := funext hx
  rw [he]
  have ha (p : MvPolynomial A K) : eval (φ ∘ x) p = aeval (φ ∘ x) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => rw [map_mul,map_mul,ha,eval_X,aeval_X]
  exact ha _
#print axioms chosenTotalPower
end
end Q484.HeightGrid

