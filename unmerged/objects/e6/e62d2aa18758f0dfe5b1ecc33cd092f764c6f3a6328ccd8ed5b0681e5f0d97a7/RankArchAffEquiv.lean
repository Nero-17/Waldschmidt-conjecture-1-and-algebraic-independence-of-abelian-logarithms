import Q484.HeightFull.MarkedOrbitIdentify
import Q484.Height.WeierstrassAction
import Q484.HeightFull.VectorCubicPresentation
import Q484.HeightComplex.MarkedSelfEquiv
import Q484.HeightFull.MarkedComplexEmbed
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]

variable (g₂ g₃ : L)
local notation "W₁" => (markedShort g₂ g₃)
local notation "C₀" => (((W₁).baseChange L).baseChange ℂ).toAffine
variable {F : Type} [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ]
theorem rankArchAffEquiv [(W₁).IsElliptic] [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (W₁).a₄ (W₁).a₆))
    (u : A.pointsOver ℂ ≃+ (C₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple C₀, tripleToAffine C₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φ₀ : A.points →+ (W₁).Point) (inj₀ : Function.Injective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) :
    ∃ b : A.pointsOver F ≃+ ((W₁).baseChange F).Point,
      (∀ a, b (restrictPoints A.variety (fieldPointArrow L F) a) =
        weierstrassBasePoint W₁ F (φ₀ a)) ∧
      (∀ z x y h, b z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) := by
  obtain ⟨b,compat⟩ := markedOrbitIdentify (F:=F) e g₂ g₃ he image u rep
  let base := restrictPoints A.variety (fieldPointArrow L F)
  have eq (a : A.points) : b (base a) = weierstrassBasePoint W₁ F (φ₀ a) := by
    by_cases ha : a = 0
    · subst a
      rw [map_zero,map_zero,map_zero,map_zero]
    have hne := (map_ne_zero_iff b b.injective).mpr
      ((map_ne_zero_iff base (fieldPoints_injective L F A.variety)).mpr ha)
    have hne' := (map_ne_zero_iff φ₀ inj₀).mpr ha
    cases hp : φ₀ a with
    | zero => exact (hne' hp).elim
    | some x y h =>
      cases hq : b (base a) with
      | zero => exact (hne hq).elim
      | some x' y' h' =>
        obtain ⟨hm,hm'⟩ := compat₀ a x y h hp
        obtain ⟨hn,hn'⟩ := compat (base a) x' y' h' hq
        let τ := IsScalarTower.toAlgHom L L F
        have heq : changeArrow τ ≫ (markedSelfEquiv A.variety a).toMul = (base a).toMul := by
          apply Over.OverMorphism.ext
          change fieldSpecMap L F ≫ fieldSpecMap L L ≫ a.toMul.left = fieldSpecMap L F ≫ a.toMul.left
          rw [markedSelfMap,Category.id_comp]
        have co (j : Fin 3) : algebraMap L F (![x,y,1] j) = ![x',y',1] j := by
          rw [← hm',← hn']
          have hn₂ : (changeArrow τ ≫ (markedSelfEquiv A.variety a).toMul).left
              (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 := by rw [heq]; exact hn
          have ht := change_eval τ _ (markedSelfEquiv A.variety a).toMul hm hn₂
            (e.app (U L 2) (sectionEquiv L 2 (ratio L 2 j)))
          refine ht.trans ?_
          generalize (changeArrow τ ≫ (markedSelfEquiv A.variety a).toMul) = v at hn₂ heq ⊢
          subst v
          rfl
        have ex : x' = algebraMap L F x := (co 0).symm
        have ey : y' = algebraMap L F y := (co 1).symm
        subst x' y'
        rfl
  exact ⟨b,eq,compat⟩
#print axioms rankArchAffEquiv
end Q484.HeightFull
