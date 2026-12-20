import Q484.HeightFull.ActionPolarSource
import Q484.Height.Heisenberg

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]

theorem actionPolarLabelChoice {I A : Type} [LinearOrder I] [AddCommGroup A]
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (g₃ : K)
    (φ₀ : C.points →+ A) (points : I → A) (ind : LinearIndependent ℤ points)
    (P : ∀ i, {j : I // i ≤ j} → C.points)
    (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (supply : ∀ x : C.points, x ≠ 0 →
      ∃ (T : Over (Spec (.of K))) (_ : GrpObj T) (_ : IsCommMonObj T)
        (π : T ⟶ C.variety) (_ : IsMonHom π), Nonempty (ActionPolarSource π e (-g₃/4) x)) :
    ∃ (torus : PairIndex I → Over (Spec (.of K))) (_ : ∀ j, GrpObj (torus j))
      (_ : ∀ j, IsCommMonObj (torus j)) (torBase : ∀ j, torus j ⟶ C.variety)
      (_ : ∀ j, IsMonHom (torBase j)),
      Nonempty (∀ (i : I) (j : {j : I // i ≤ j}),
        ActionPolarSource (torBase ⟨(i,j.val),j.property⟩) e (-g₃/4) (P i j)) := by
  have hn (i : I) (j : {j : I // i ≤ j}) : P i j ≠ 0 := by
    intro hp
    exact ind.ne_zero j.val ((labels i j).symm.trans ((congrArg φ₀ hp).trans (map_zero φ₀)))
  have each := fun j : PairIndex I =>
    supply _ (hn j.val.1 ⟨j.val.2,j.property⟩)
  choose torus grp comm torBase mon data using each
  exact ⟨torus,grp,comm,torBase,mon,⟨fun i j => Classical.choice (data ⟨(i,j.val),j.property⟩)⟩⟩

#print axioms actionPolarLabelChoice
end Q484.HeightFull
