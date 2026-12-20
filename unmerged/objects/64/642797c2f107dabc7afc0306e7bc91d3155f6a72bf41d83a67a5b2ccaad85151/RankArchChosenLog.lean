import Q484.HeightComplex.RankArchTowerSelected
import Q484.HeightComplex.MarkedSelfArchBase
import Q484.HeightFull.RankArchValueEmbed
import Q484.Height.WeierstrassAction
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height Q484.Main Q484.Curve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [NumberField K] [DecidableEq K] [Field F] [CharZero F]
  [DecidableEq F] [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
  {A : AbelianVariety K}

theorem rankArchChosenLog (e : A.variety.left ⟶ space (Fin 3) K) (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (identify : A.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compatF : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
    (φK : A.points →+ (markedShort g₂ g₃).Point)
    (surK : Function.Surjective φK) (injK : Function.Injective φK)
    (compatK : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
    (logK : (markedShort g₂ g₃).Point → ℂ) (logF : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ) :
    let W := markedShort g₂ g₃
    let mK := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let mF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let f := markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)
    let φ := u.trans (mK.trans f.symm)
    let τ := f.trans mF.symm
    ∀ (same : ∀ a, logF (φ (restrictPoints A.variety (fieldPointArrow K ℂ) a)) = logK (φK a))
      (projC : ℂ →+ A.pointsOver ℂ) (ll : ∀ a, φ (projC (logF a)) = a),
    let exp := τ.toAddMonoidHom.comp (φ.toAddMonoidHom.comp projC)
    let log := fun a => logF (τ.symm (complexPointEmbedding W F a))
    (∀ a, exp (log a) = complexPointEmbedding W F a) ∧
    (∀ a, log (weierstrassBasePoint W F a) = logK a) ∧
    (∀ x, τ (φ (restrictPoints A.variety (fieldTowerArrow K F ℂ) x)) =
      complexPointEmbedding W F (identify x)) := by
  intro W mK mF f φ τ same projC ll exp log
  refine ⟨?_,?_,?_⟩
  · intro a
    change τ (φ (projC (logF (τ.symm _)))) = _
    rw [ll,τ.apply_symm_apply]
  · intro a
    obtain ⟨x,rfl⟩ := surK a
    have hb := (Q484.HeightComplex.markedSelfArchBase e g₂ g₃ u rep φK injK compatK).2 x
    have eq : mF (complexPointEmbedding W F (weierstrassBasePoint W F (φK x))) =
        markedMapPoint (algebraMap K ℂ) g₂ g₃ (φK x) := by
      apply markedPoint_unique two_ne_zero
      · rw [map_eq_zero_iff _ mF.injective,map_eq_zero_iff _ (complexPointEmbedding_injective _ _),
          map_eq_zero_iff _ (markedMapPoint_injective _ _ _)]
        cases φK x with
        | zero => simp
        | some a b h => constructor <;> intro h₀ <;> cases h₀
      · unfold mF
        rw [markedTransport_x,markedMapPoint_X]
        cases φK x with
        | zero => exact (map_zero _).symm
        | some a b h => exact (IsScalarTower.algebraMap_apply K F ℂ a).symm
      · unfold mF
        rw [markedTransport_y,markedMapPoint_Y]
        cases φK x with
        | zero => exact (map_zero _).symm
        | some a b h =>
          change 2 * algebraMap F ℂ (algebraMap K F b) = algebraMap K ℂ (2*b)
          rw [← IsScalarTower.algebraMap_apply,map_mul,map_ofNat]
    rw [← same x,← hb]
    change logF (f.symm (mF _)) = logF (f.symm ((u.trans mK) ((u.trans mK).symm _)))
    rw [eq,AddEquiv.apply_symm_apply]
  · intro x
    have h := rankArchTowerPsi e g₂ g₃ u rep identify.toAddMonoidHom identify.injective compatF x
    change u.symm (mK.symm (mF (complexPointEmbedding W F (identify x)))) =
      restrictPoints A.variety (fieldTowerArrow K F ℂ) x at h
    rw [← h]
    change mF.symm (f (f.symm (mK (u (u.symm (mK.symm (mF _))))))) = _
    rw [u.apply_symm_apply,mK.apply_symm_apply,f.apply_symm_apply,mF.symm_apply_apply]

#print axioms rankArchChosenLog
end Q484.HeightFull
