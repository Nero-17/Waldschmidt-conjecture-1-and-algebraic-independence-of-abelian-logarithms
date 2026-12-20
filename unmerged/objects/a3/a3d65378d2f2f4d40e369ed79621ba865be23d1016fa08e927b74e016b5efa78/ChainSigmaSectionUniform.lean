import Q484.SingleCrystal.ChainSigmaSectionGalois
import Q484.SingleCrystal.ChainSigmaSectionGround
import Q484.SingleCrystal.ChainSigmaSectionExceptional
open Q484.HeightFull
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

local notation "src" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
theorem chainSigmaSectionUniform [IsGalois K L]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ A) [IsMonHom i] [Mono i]
    (f : A ⟶ B) [IsMonHom f]
    (zero : i ≫ f = 1) (ex : ∀ U (a : U ⟶ A), a ≫ f = 1 → ∃ b, b ≫ i = a)
    (k : (mapFieldPoints (L:=L) f).ker ≃+ Additive Lˣ)
    (hl : ∀ t, (k.symm t).val = curveTorusInjection L mul i t)
    (charts : ∀ a : B.left, ∃ U : B.left.Opens, a ∈ U ∧
      ∃ σ : openSource B U ⟶ A, σ ≫ f = openArrow B U)
    (r : fieldRows B L → fieldRows A L) (hr : ∀ a, mapFieldPoints f (r a) = a)
    (Q : fieldRows B L)
    (ordinary : ∀ (g : L ≃ₐ[K] L) a, a ≠ 0 → a ≠ Q → a ≠ -Q → g • r a = r (g • a))
    (exceptional : ∀ a, a = 0 ∨ a = Q ∨ a = -Q →
      ∃ x, r a = restrictPoints A (fieldPointArrow K L) x) :
    ∃ s₀ : schemePoints B src → schemePoints A src, (∀ a, markedGroundMap f (s₀ a) = a) ∧
      (∀ a, restrictPoints A (fieldPointArrow K L) (s₀ a) = r (restrictPoints B (fieldPointArrow K L) a)) ∧
      ∀ (M : Type) [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M] [IsGalois M L]
        (κ : (mapFieldPoints (L:=M) f).ker ≃+ Additive Mˣ),
        (∀ t, (κ.symm t).val = curveTorusInjection M mul i t) →
        ∃ s : fieldRows B M → fieldRows A M, (∀ a, mapFieldPoints f (s a) = a) ∧
          (∀ a, towerPoints K M L A (s a) = r (towerPoints K M L B a)) ∧
          (∀ (g : M ≃ₐ[K] M) a, g • s a = s (g • a)) ∧
          ∀ a, restrictPoints A (fieldPointArrow K M) (s₀ a) = s (restrictPoints B (fieldPointArrow K M) a) := by
  have eqv := chainSigmaSectionExceptional f r hr Q ordinary exceptional
  obtain ⟨κ₀,hκ₀⟩ := chainRootPureKernel (F:=K) mul i f zero ex
  obtain ⟨sK,hsK,hsec,_⟩ := chainSigmaSectionGalois mul i f κ₀ hκ₀ k hl charts r hr eqv
  obtain ⟨s₀,h₀,hL,all⟩ := chainSigmaSectionGround f r sK hsK hsec
  refine ⟨s₀,h₀,hL,?_⟩
  intro M _ _ _ _ _ _ κ hk
  obtain ⟨s,hs,sec,galois⟩ := chainSigmaSectionGalois mul i f κ hk k hl charts r hr eqv
  exact ⟨s,hs,sec,galois,all M s sec⟩
#print axioms chainSigmaSectionUniform
end Q484.JointCrystal
