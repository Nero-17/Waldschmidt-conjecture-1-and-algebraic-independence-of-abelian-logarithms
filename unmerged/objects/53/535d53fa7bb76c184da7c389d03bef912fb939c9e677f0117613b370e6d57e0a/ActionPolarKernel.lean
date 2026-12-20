import Q484.HeightFull.ActionKernel
import Q484.HeightFull.GeometricKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {T B : Over (Spec (.of K))} [GrpObj B]
    (π : T ⟶ B) (inc : schemeTorus K Unit ⟶ T)

theorem actionPolarPullback (hzero : inc ≫ π = 1)
    (ker : ∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y) :
    IsPullback inc (lineBase _) π 1 := by
  have hc : inc ≫ π = lineBase _ ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B) := by
    rw [MonObj.comp_one,hzero]
  have hl (s : PullbackCone π (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B)) :
      ∃! z : s.pt ⟶ schemeTorus K Unit, z ≫ inc = s.fst :=
    ker s.pt s.fst (s.condition.trans (MonObj.comp_one s.snd))
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hc (fun s => (hl s).exists.choose)
    (fun s => (hl s).exists.choose_spec) (fun _ => lineBase_unique _ _) ?_)
  intro s m hm _
  exact (hl s).unique hm (hl s).exists.choose_spec

theorem actionPolarKernel [GrpObj T] [IsCommMonObj T] [IsCommMonObj B] [IsMonHom π]
    [Algebra K ℂ] {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1)
    (z : schemePoints T (Over.mk (fieldSpecMap K ℂ))) (hz : mapFieldPoints (L:=ℂ) π z = 0) :
    ∃ l : ℂˣ, z.toMul = unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc := by
  have hw : z.toMul ≫ π = fieldPointArrow K ℂ ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B) := by
    rw [MonObj.comp_one]
    exact congrArg Additive.toMul hz
  obtain ⟨v,hv⟩ := unitPoint_bijective.surjective (sq.lift _ _ hw)
  refine ⟨(v ()).toMul,?_⟩
  rw [show (fun _ : Unit => Additive.ofMul (v ()).toMul) = v by funext j; cases j; rfl,
    hv,sq.lift_fst]

#print axioms actionPolarPullback
#print axioms actionPolarKernel
end Q484.Height
