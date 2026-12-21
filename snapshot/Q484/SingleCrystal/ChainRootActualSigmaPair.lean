import Q484.SingleCrystal.ChainRootActualSigma
import Q484.SingleCrystal.ChainRootActualVector
open Q484.Upper Q484.Height.ComplexFactor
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

local notation "pair(" i "," j ")" => (Subtype.mk (i,Subtype.val j) (Subtype.property j) : PairIndex I)

theorem chainRootActualSigmaPair [IsGalois K L] [Algebra L ℂ] [DecidableEq L]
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
    (marks : I → schemePoints B src) :
    let Q := fun j : PairIndex I => restrictPoints B (fieldPointArrow K L) (marks j.val.2)
    ∀
    (ordinary : ∀ j (g : L ≃ₐ[K] L) a, a ≠ 0 → a ≠ Q j → a ≠ -Q j → g • r j a = r j (g • a))
    (exceptional : ∀ j a, a = 0 ∨ a = Q j ∨ a = -Q j →
      ∃ x, r j a = restrictPoints (H j) (fieldPointArrow K L) x),
    let Log := fun a => Function.invFun d.exp (complexPointEmbedding W L (b a))
    (∀ j a c, algebraMap L ℂ ((k j ⟨r j a + r j c - r j (a+c), by
      change mapFieldPoints (L:=L) (f j) _ = 0
      rw [map_sub,map_add,hr,hr,hr,sub_self]⟩).toMul : L) =
      sigmaMultiply D (Log a) (Log c) (Log (Q j))) →
    ∃ s₀ : ∀ i (j : upperMarks i), schemePoints B src → schemePoints (H pair(i,j)) src,
      (∀ i j a, markedGroundMap (f pair(i,j)) (s₀ i j a) = a) ∧
      ∀ (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F] [IsGalois F L]
        [Algebra F ℂ] [IsScalarTower F L ℂ] [DecidableEq F]
        (κ : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ),
        (∀ j t, ((κ j).symm t).val = curveTorusInjection F mul (inc j) t) →
        ∀ (φ : fieldRows B F →+ Point (W.baseChange F)),
        (∀ a, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ a) = b (towerPoints K F L B a)) →
        ∀ (mark : ∀ i : I, upperMarks i → fieldRows B F),
        (∀ i j, mark i j = restrictPoints B (fieldPointArrow K F) (marks j.val)) →
        let u := (bettiPointCast (bettiComplexEq W F L)).toAddMonoidHom.comp d.exp
        let log := fun a => Function.invFun u (complexPointEmbedding W F a)
        ∃ S : ∀ i (j : upperMarks i), fieldRows B F → fieldRows (H pair(i,j)) F,
        ∃ hs : ∀ i j a, mapFieldPoints (f pair(i,j)) (S i j a) = a,
          (∀ (g : F ≃ₐ[K] F) i j a, g • S i j a = S i j (g • a)) ∧
          (∀ i j a c, algebraMap F ℂ ((κ pair(i,j) ⟨S i j a + S i j c - S i j (a+c), by
            change mapFieldPoints (L:=F) (f pair(i,j)) _ = 0
            rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) =
            sigmaMultiply D (log (φ a)) (log (φ c)) (log (φ (mark i j)))) ∧
          ∀ i j a, restrictPoints (H pair(i,j)) (fieldPointArrow K F) (s₀ i j a) =
            S i j (restrictPoints B (fieldPointArrow K F) a) := by
  intro Q ordinary exceptional Log realize
  obtain ⟨s₀,hs₀,_,all⟩ := chainRootActualSigma W d h mul inc f zero ex k hl b charts r hr Q
    ordinary exceptional realize
  refine ⟨fun i j => s₀ pair(i,j), fun i j => hs₀ pair(i,j), ?_⟩
  intro F _ _ _ _ _ _ _ _ _ κ hk φ cast mark markEq u log
  let q := fun j : PairIndex I => restrictPoints B (fieldPointArrow K F) (marks j.val.2)
  obtain ⟨S,hs,_,equiv,hμ,ts⟩ := all F κ hk φ cast q
    (fun j => chainSigmaGroundTower F B (marks j.val.2))
  refine ⟨fun i j => S pair(i,j),fun i j => hs pair(i,j),fun g i j => equiv g pair(i,j),
    ?_,fun i j => ts pair(i,j)⟩
  intro i j a c
  rw [markEq]
  exact hμ pair(i,j) a c

#print axioms chainRootActualSigmaPair
end Q484.JointCrystal
