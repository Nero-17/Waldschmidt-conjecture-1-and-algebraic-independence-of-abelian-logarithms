import Q484.HeightFull.ActualBostCotangentAll
import Q484.Geometry.ExtensionDescent
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

noncomputable def actualBostDiff (u z : ActualArrowOver E F L)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)) :
    schemePoints E.total T →+ schemePoints F.total T where
  toFun x := Additive.ofMul (u.app s x.toMul) - Additive.ofMul (z.app s x.toMul)
  map_zero' := by
    have one (f : ActualArrowOver E F L) : f.app s 1 = 1 := by
      have h := f.mul s 1 1
      rw [one_mul] at h
      exact mul_left_cancel (show f.app s 1 * f.app s 1 = f.app s 1 * 1 by rw [← h,mul_one])
    change Additive.ofMul (u.app s 1) - Additive.ofMul (z.app s 1) = 0
    rw [one,one,sub_self]
  map_add' x y := by
    change Additive.ofMul (u.app s (x.toMul * y.toMul)) - Additive.ofMul (z.app s (x.toMul * y.toMul)) = _
    have eq (a b : T ⟶ F.total) : Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b := rfl
    rw [u.mul,z.mul,eq,eq]
    abel

theorem actualBostDiffNat (u z : ActualArrowOver E F L)
    {T U : Over (Spec (.of K))} (a : U ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : T ⟶ E.total) :
    a ≫ (actualBostDiff u z s (Additive.ofMul x)).toMul =
    (actualBostDiff u z (a ≫ s) (Additive.ofMul (a ≫ x))).toMul := by
  have h := map_sub (restrictPoints F.total a) (Additive.ofMul (u.app s x)) (Additive.ofMul (z.app s x))
  change _ = Additive.ofMul (a ≫ u.app s x) - Additive.ofMul (a ≫ z.app s x) at h
  rw [u.natural,z.natural] at h
  exact congrArg Additive.toMul h

theorem actualBostDiffFiber (hd : E.degree = 1) (u z : ActualArrowOver E F L)
    (b : Fin F.degree → L) (hu : actualBostAll u b) (hz : actualBostAll z b)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x y : T ⟶ E.total) (h : x ≫ E.projection = y ≫ E.projection) :
    actualBostDiff u z s (Additive.ofMul x) = actualBostDiff u z s (Additive.ofMul y) := by
  have hk : Additive.ofMul x - Additive.ofMul y ∈ (E.project T).ker := by
    rw [AddMonoidHom.mem_ker,map_sub]
    change Additive.ofMul (x ≫ E.projection) - Additive.ofMul (y ≫ E.projection) = 0
    rw [h,sub_self]
  rw [E.project_kernel] at hk
  obtain ⟨v,hv⟩ := hk
  let i : Fin E.degree := ⟨0,by omega⟩
  have hi : v = fun _ => v i := by
    funext j
    exact congrArg v (Fin.ext (by omega))
  rw [← sub_eq_zero,← map_sub,← hv,hi]
  exact sub_eq_zero.mpr ((hu T s (v i)).symm.trans (hz T s (v i)))
end Q484.HeightFull

