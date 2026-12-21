import Q484.SingleCrystal.ChainRootKernelRestrict
import Q484.SingleCrystal.WindowBettiPoint
import Q484.HeightFull.AbscissaPoint
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K)
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y)
include hb in
theorem chainRootBettiGround :
    ∃ read : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) →+ W.Point,
      Function.Injective read ∧ ∀ y, b (restrictPoints B (fieldPointArrow K L) y) =
        abscissaPoint W (algebraMap K L) (read y) := by
  obtain ⟨φ,_,cast,_⟩ := windowBettiPoint (M:=K) W B b hb
  let j := abscissaPoint W (algebraMap K L)
  have inj := abscissaPoint_injective W (algebraMap K L)
  let r := b.toAddMonoidHom.comp (restrictPoints B (fieldPointArrow K L))
  have desc (y : schemePoints B (Over.mk (𝟙 (Spec (.of K))))) : ∃ x, j x = r y := by
    change ∃ x, j x = b (restrictPoints B (fieldPointArrow K L) y)
    have t : towerPoints K K L B (restrictPoints B (fieldPointArrow K K) y) =
        restrictPoints B (fieldPointArrow K L) y := by
      have e : towerArrow K K L ≫ fieldPointArrow K K = fieldPointArrow K L := by
        apply Over.OverMorphism.ext
        change fieldSpecMap K L ≫ Spec.map (𝟙 (CommRingCat.of K)) = fieldSpecMap K L
        simp
      change Additive.ofMul (towerArrow K K L ≫ fieldPointArrow K K ≫ y.toMul) = _
      rw [← Category.assoc,e]
      rfl
    rw [← t,← cast]
    cases φ (restrictPoints B (fieldPointArrow K K) y) with
    | zero => exact ⟨0,rfl⟩
    | some x z h =>
      have hn : W.Nonsingular x z := (W.map_nonsingular (algebraMap K K).injective x z).mp h
      exact ⟨.some x z hn,rfl⟩
  choose f hf using desc
  let read : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) →+ W.Point := {
    toFun := f
    map_zero' := inj (by rw [hf,map_zero,map_zero])
    map_add' := fun a c => inj (by rw [hf,map_add,map_add,hf,hf]) }
  refine ⟨read,?_,fun y => (hf y).symm⟩
  intro a c e
  exact fieldPoints_injective K L B (b.injective
    ((hf a).symm.trans ((congrArg j e).trans (hf c))))
#print axioms chainRootBettiGround
end Q484.JointCrystal
