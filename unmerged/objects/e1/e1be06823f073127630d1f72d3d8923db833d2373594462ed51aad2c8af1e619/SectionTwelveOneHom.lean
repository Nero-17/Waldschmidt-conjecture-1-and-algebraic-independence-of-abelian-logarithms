import Q484.Curve.StollHomRank
import Q484.Rank.TensorLog

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

/-- Group homomorphisms of schemes, with addition induced by the target. -/
noncomputable def sectionTwelveOneHom (B Y : AbelianVariety k) :
    AddSubgroup (schemePoints Y.variety B.variety) where
  carrier := {u | IsMonHom u.toMul}
  zero_mem' := by
    change IsMonHom (1 : B.variety ⟶ Y.variety)
    rw [CategoryTheory.Hom.one_def]
    infer_instance
  add_mem' := by
    intro u v hu hv
    letI : IsMonHom u.toMul := hu
    letI : IsMonHom v.toMul := hv
    change IsMonHom (u.toMul * v.toMul)
    rw [CategoryTheory.Hom.mul_def]
    infer_instance
  neg_mem' := by
    intro u hu
    letI : IsMonHom u.toMul := hu
    change IsMonHom u.toMul⁻¹
    infer_instance

/-- The only finiteness input here is Milne, Abelian Varieties, Theorem 12.5.
A surjection onto the rationalized point actions suffices for the upper bound. -/
theorem sectionTwelveOneHomBound (B Y : AbelianVariety k)
    [Module.Finite ℤ (sectionTwelveOneHom B Y)] :
    FiniteDimensional ℚ (stollHomSpace B Y) ∧
    finrank ℚ (stollHomSpace B Y) ≤
      finrank ℚ (TensorProduct ℤ ℚ (sectionTwelveOneHom B Y)) := by
  let ev : sectionTwelveOneHom B Y →+ (B.points → TensorProduct ℤ ℚ Y.points) :=
    { toFun := fun u x => rationalTensor Y.points (restrictPoints Y.variety x.toMul u.val)
      map_zero' := by
        funext x
        exact (map_zero ((rationalTensor Y.points).comp (restrictPoints Y.variety x.toMul)))
      map_add' := by
        intro u v
        funext x
        exact map_add ((rationalTensor Y.points).comp (restrictPoints Y.variety x.toMul)) u.val v.val }
  have incl : stollHomSpace B Y ≤ LinearMap.range (rationalLift ev) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    let u : sectionTwelveOneHom B Y := ⟨Additive.ofMul f,hf⟩
    exact ⟨rationalTensor _ u,rationalLift_apply ev u⟩
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion incl) (Submodule.inclusion_injective incl),
    (Submodule.finrank_mono incl).trans (LinearMap.finrank_range_le (rationalLift ev))⟩

end Q484.Curve

