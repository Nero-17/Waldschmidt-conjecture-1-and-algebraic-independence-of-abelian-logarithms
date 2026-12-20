import Q484.MixedSlots.ThreeShiftLabels
import Q484.MixedSlots.ThreeGridTorsionEval
import Q484.MixedSlots.ThreeGridBetaRead
import Q484.MixedSlots.ThreeShiftBeta
import Q484.MixedSlots.ThreeGridVector
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  {A : Type} (t : Multiplicative (Fin 6 → ZMod N) ≃ A)
  {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
  (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
  (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)
open Q484.FourierCut Q484.Smooth Q484.Arch Q484.Mixed Q484.Local
open scoped PeriodPair
include hU in
theorem threeGridModelN6 [Normal K L]
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (param : ∀ i, threeShiftParam d hi i) :
    let pp := threeShiftPair d hi
    let coords := fun x : Fin 6 → Fin N => threeGridVector pp (threeShiftArgument d e)
      (threeShiftArgumentSecond e (threeShiftPeriods d hi)) (fun k => (gridPoint x k : ℂ))
     ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) →
      ∀ y, ∀ i,
      let W := ((E i).baseChange L).baseChange ℂ
      ∃ (g : L ≃ₐ[K] L) (z : Point ((E i).baseChange L) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ c, algebraMap L ℂ (g (algebraMap M L c)) = φ c) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (E i) g P) false + W.a₃) ∧
      v.val = N • z ((threeShiftLabel d e t y i).val) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z ((threeShiftLabel d e t y i).val)),
        ℘[pp i] (z ((threeShiftLabel d e t y i).val)), ℘'[pp i] (z ((threeShiftLabel d e t y i).val))] j := by
  intro pp coords φ γ hφ y i W
  obtain ⟨g,hg,hgT⟩ := threeShiftLabels d e t U hU γ
  let x := residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd
  have hT : threeShiftComplexPoint d e x i =
      threeGridTorsionMap (E i) g (threeShiftLabel d e t y i).val := (hgT y i).2.symm
  obtain ⟨z,η,v,_,shift,add,mem,coord,hv,hz,hη⟩ :=
    threeShiftBeta d e hi param x i (threeGridTorsionMap (E i) g)
      (threeGridTorsionInj (E i) g) _ hT
  refine ⟨g,z,η,v,?_,shift,add,mem,coord,hv,?_⟩
  · intro c
    rw [← AlgEquiv.restrictNormal_commutes g M c,hg,hφ]
  · intro j
    rw [hz,hη]
    rfl
#print axioms threeGridModelN6
end
end Q484.ChartPhysical

