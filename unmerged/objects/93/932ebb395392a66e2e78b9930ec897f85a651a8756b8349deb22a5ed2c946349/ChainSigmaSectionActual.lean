import Q484.SingleCrystal.ChainSigmaSectionGalois
import Q484.SingleCrystal.ChainSigmaSectionScheme
import Q484.SingleCrystal.ChainSigmaSectionExceptional
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  [Algebra F L] [IsScalarTower K F L]
  {G A B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
  [GrpObj B] [IsCommMonObj B]
  [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]

open Q484.Height Q484.HeightFull Q484.HeightGrid WeierstrassCurve.Affine
theorem chainSigmaSectionActual [Normal K F] [IsGalois F L] [Normal K L] [Algebra F ℂ] [Algebra L ℂ] [IsScalarTower F L ℂ]
    [DecidableEq F] [DecidableEq L] (W : WeierstrassCurve.Affine K) (d : CurveBetti W L)
    {S : ℂ → ℂ} {quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S d.Λ quasi)
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ A) [IsMonHom i] [Mono i]
    (f : A ⟶ B) [IsMonHom f]
    (κ : (mapFieldPoints (L:=F) f).ker ≃+ Additive Fˣ)
    (hk : ∀ t, (κ.symm t).val = curveTorusInjection F mul i t)
    (k : (mapFieldPoints (L:=L) f).ker ≃+ Additive Lˣ)
    (hl : ∀ t, (k.symm t).val = curveTorusInjection L mul i t)
    (φ : fieldRows B F →+ Point (W.baseChange F)) (b : fieldRows B L →+ Point (W.baseChange L))
    (cast : ∀ a, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ a) = b (towerPoints K F L B a))
    (charts : ∀ a : B.left, ∃ U : B.left.Opens, a ∈ U ∧
      ∃ σ : openSource B U ⟶ A, σ ≫ f = openArrow B U)
    (r : fieldRows B L → fieldRows A L) (hr : ∀ a, mapFieldPoints f (r a) = a)
    (q : fieldRows B F) (Q : fieldRows B L) (mark : towerPoints K F L B q = Q)
    (ordinary : ∀ (g : L ≃ₐ[K] L) a, a ≠ 0 → a ≠ Q → a ≠ -Q → g • r a = r (g • a))
    (exceptional : ∀ a, a = 0 ∨ a = Q ∨ a = -Q →
      ∃ x, r a = restrictPoints A (fieldPointArrow K L) x) :
    let u := (bettiPointCast (bettiComplexEq W F L)).toAddMonoidHom.comp d.exp
    let log := fun a => Function.invFun u (complexPointEmbedding W F a)
    let Log := fun a => Function.invFun d.exp (complexPointEmbedding W L (b a))
    (∀ a c, algebraMap L ℂ ((k ⟨r a + r c - r (a+c), by
      change mapFieldPoints (L:=L) f _ = 0
      rw [map_sub,map_add,hr,hr,hr,sub_self]⟩).toMul : L) =
      sigmaMultiply S (Log a) (Log c) (Log Q)) →
    ∃ s : fieldRows B F → fieldRows A F, ∃ hs : ∀ a, mapFieldPoints f (s a) = a,
      (∀ a, towerPoints K F L A (s a) = r (towerPoints K F L B a)) ∧
      (∀ (g : F ≃ₐ[K] F) a, g • s a = s (g • a)) ∧
      ∀ a c, algebraMap F ℂ ((κ ⟨s a + s c - s (a+c), by
      change mapFieldPoints (L:=F) f _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) =
      sigmaMultiply S (log (φ a)) (log (φ c)) (log (φ q)) := by
  intro u log Log realize
  obtain ⟨s,hs,sec,eqv⟩ := chainSigmaSectionGalois mul i f κ hk k hl charts r hr
    (chainSigmaSectionExceptional f r hr Q ordinary exceptional)
  exact ⟨s,hs,sec,eqv,chainSigmaSectionScheme W d h mul i f κ hk k hl φ b cast s hs r hr sec q Q mark realize⟩
#print axioms chainSigmaSectionActual
end Q484.JointCrystal
