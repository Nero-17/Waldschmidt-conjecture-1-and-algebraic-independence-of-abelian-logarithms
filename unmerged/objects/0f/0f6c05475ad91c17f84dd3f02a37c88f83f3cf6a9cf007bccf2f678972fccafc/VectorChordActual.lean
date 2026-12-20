import Q484.HeightFull.VectorChordKernel
import Q484.Geometry.AmbientKernel

namespace Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.HeightGrid

theorem vectorChordReadback {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (u : ℂ →+ A) (s : A → G) (i : ℂ →+ G) (π : G →+ A) (T : G → ℂ)
    (proj : ∀ a, π (s a) = a) (read : ∀ x, π x = 0 → i (T x) = x)
    (z w : ℂ) :
    i (T (s (u z) + s (u w) - s (u (z+w)))) = s (u z) + s (u w) - s (u (z+w)) := by
  apply read
  rw [map_sub,map_add,proj,proj,proj,map_add,sub_self]

theorem vectorChordProjection {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1) :
    ∃ i : ℂ →+ E.ambientPoints ℂ, Function.Injective i ∧
      (∀ c, E.project _ (i c) = 0) ∧
      (∀ x : E.ambientPoints ℂ, E.project _ x = 0 → ∃ c, i c = x) ∧
      ∀ c, i c = E.ambientKernel ℂ (fun _ => c) := by
  let j : Fin E.degree := ⟨0,by rw [deg]; decide⟩
  let i : ℂ →+ E.ambientPoints ℂ := (E.ambientKernel ℂ).comp
    { toFun := fun c _ => c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨i,?_,?_,?_,fun _ => rfl⟩
  · intro a b h
    have h' := congrFun (E.faithful (Over.mk (fieldSpecMap K ℂ)) h) j
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).1 h'
  · intro c
    apply (E.exactness _ (i c)).mpr
    exact ⟨fun _ => (Scheme.ΓSpecIso (.of ℂ)).inv c,rfl⟩
  · intro x hx
    obtain ⟨v,rfl⟩ := E.project_ker_le_ambientKernel ℂ (show x ∈ (E.project _).ker from hx)
    refine ⟨v j, congrArg (E.ambientKernel ℂ) (funext fun k => congrArg v ?_)⟩
    apply Fin.ext
    have h := k.isLt
    change 0 = k.val
    omega

#print axioms vectorChordProjection
#print axioms vectorChordReadback
end Q484.Height.MarkedProjection

