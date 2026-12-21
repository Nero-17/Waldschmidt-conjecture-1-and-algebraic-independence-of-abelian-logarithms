import Q484.HeightFull.ActualBostCotangentLocal

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)

theorem actualBostArrowCoverPoint (hd : E.degree = 1)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total) (j : Bool) (a : T ⟶ U j)
    (hs : a ≫ σ j = s) (hx : (a ≫ r j) ≫ E.projection = x ≫ E.projection) :
    ∃ y, actualBostLocal b σ r t s x y := by
  have e : E.project T (Additive.ofMul x - Additive.ofMul (a ≫ r j)) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Additive.ofMul hx.symm
  obtain ⟨v,hv⟩ := (E.exactness T _).mp e
  let i : Fin E.degree := ⟨0, by omega⟩
  have ev : v = fun _ => v i := by
    funext k
    exact congrArg v (Fin.ext (by omega))
  refine ⟨_, j, a, v i, hs, ?_, rfl⟩
  rw [← ev]
  have h := sub_eq_iff_eq_add.mp hv.symm
  rw [add_comm] at h
  exact congrArg Additive.toMul h

#print axioms actualBostArrowCoverPoint
end Q484.HeightFull
