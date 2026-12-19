import Q484.SingleCrystal.ChainSigmaSectionUniform
import Q484.SingleCrystal.ChainSigmaSectionScheme
import Q484.Height.SchemeFibre
open Q484.HeightFull
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed Q484.Height Q484.Crystal Q484.HeightGrid WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
variable {I K L : Type} [LinearOrder I] [Field K] [Field L] [Algebra K L]
  {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
  {H : PairIndex I → Over (Spec (.of K))}
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)]
  [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
local notation "src" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

theorem chainRootActualSigma [IsGalois K L] [Algebra L ℂ] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (d : CurveBetti W L)
    {D : ℂ → ℂ} {quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods D d.Λ quasi)
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (f : ∀ j, H j ⟶ B) [∀ j, IsMonHom (f j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a)
    (k : ∀ j, (mapFieldPoints (L:=L) (f j)).ker ≃+ Additive Lˣ)
    (hl : ∀ j t, ((k j).symm t).val = curveTorusInjection L mul (inc j) t)
    (b : fieldRows B L →+ Point (W.baseChange L))
    (charts : ∀ j (a : B.left), ∃ U : B.left.Opens, a ∈ U ∧
      ∃ σ : openSource B U ⟶ H j, σ ≫ f j = openArrow B U)
    (r : ∀ j, fieldRows B L → fieldRows (H j) L) (hr : ∀ j a, mapFieldPoints (f j) (r j a) = a)
    (Q : PairIndex I → fieldRows B L)
    (ordinary : ∀ j (g : L ≃ₐ[K] L) a, a ≠ 0 → a ≠ Q j → a ≠ -Q j → g • r j a = r j (g • a))
    (exceptional : ∀ j a, a = 0 ∨ a = Q j ∨ a = -Q j →
      ∃ x, r j a = restrictPoints (H j) (fieldPointArrow K L) x) :
    let Log := fun a => Function.invFun d.exp (complexPointEmbedding W L (b a))
    (∀ j a c, algebraMap L ℂ ((k j ⟨r j a + r j c - r j (a+c), by
      change mapFieldPoints (L:=L) (f j) _ = 0
      rw [map_sub,map_add,hr,hr,hr,sub_self]⟩).toMul : L) =
      sigmaMultiply D (Log a) (Log c) (Log (Q j))) →
    ∃ s₀ : ∀ j, schemePoints B src → schemePoints (H j) src,
      (∀ j a, markedGroundMap (f j) (s₀ j a) = a) ∧
      (∀ j a, restrictPoints (H j) (fieldPointArrow K L) (s₀ j a) = r j (restrictPoints B (fieldPointArrow K L) a)) ∧
      ∀ (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F] [IsGalois F L]
        [Algebra F ℂ] [IsScalarTower F L ℂ] [DecidableEq F]
        (κ : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ),
        (∀ j t, ((κ j).symm t).val = curveTorusInjection F mul (inc j) t) →
        ∀ (φ : fieldRows B F →+ Point (W.baseChange F)),
        (∀ a, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ a) = b (towerPoints K F L B a)) →
        ∀ (q : PairIndex I → fieldRows B F), (∀ j, towerPoints K F L B (q j) = Q j) →
        let u := (bettiPointCast (bettiComplexEq W F L)).toAddMonoidHom.comp d.exp
        let log := fun a => Function.invFun u (complexPointEmbedding W F a)
        ∃ S : ∀ j, fieldRows B F → fieldRows (H j) F, ∃ hs : ∀ j a, mapFieldPoints (f j) (S j a) = a,
          (∀ j a, towerPoints K F L (H j) (S j a) = r j (towerPoints K F L B a)) ∧
          (∀ (g : F ≃ₐ[K] F) j a, g • S j a = S j (g • a)) ∧
          (∀ j a c, algebraMap F ℂ ((κ j ⟨S j a + S j c - S j (a+c), by
            change mapFieldPoints (L:=F) (f j) _ = 0
            rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) =
            sigmaMultiply D (log (φ a)) (log (φ c)) (log (φ (q j)))) ∧
          ∀ j a, restrictPoints (H j) (fieldPointArrow K F) (s₀ j a) = S j (restrictPoints B (fieldPointArrow K F) a) := by
  intro Log realize
  choose s₀ hs₀ hL all using fun j => chainSigmaSectionUniform mul (inc j) (f j) (zero j) (ex j)
    (k j) (hl j) (charts j) (r j) (hr j) (Q j) (ordinary j) (exceptional j)
  refine ⟨s₀,hs₀,hL,?_⟩
  intro F _ _ _ _ _ _ _ _ _ κ hk φ cast q mark u log
  choose S hs sec equiv ts using fun j => all j F (κ j) (hk j)
  refine ⟨S,hs,sec,fun g j => equiv j g,?_,ts⟩
  intro j
  exact chainSigmaSectionScheme W d h mul (inc j) (f j) (κ j) (hk j) (k j) (hl j) φ b cast
    (S j) (hs j) (r j) (hr j) (sec j) (q j) (Q j) (mark j) (realize j)

#print axioms chainRootActualSigma
end Q484.JointCrystal
