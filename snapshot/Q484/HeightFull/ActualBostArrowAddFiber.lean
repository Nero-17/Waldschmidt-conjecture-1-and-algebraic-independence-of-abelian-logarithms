import Q484.HeightFull.ActualBostArrowAdd
import Q484.Geometry.ExtensionDescent
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}

namespace ActualBostTranslation
variable (u : ActualBostTranslation E F b) {T U : Over (Spec (.of K))}
def defect (s : T ⟶ Over.mk (fieldSpecMap K L)) (x y : T ⟶ E.total) : T ⟶ F.total :=
  (Additive.ofMul (u.app s (x*y)) + Additive.ofMul (u.app s 1) -
    (Additive.ofMul (u.app s x) + Additive.ofMul (u.app s y))).toMul

theorem defectNat (a : U ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L)) (x y : T ⟶ E.total) :
    a ≫ u.defect s x y = u.defect (a ≫ s) (a ≫ x) (a ≫ y) := by
  apply Additive.ofMul.injective
  change restrictPoints F.total a (Additive.ofMul (u.app s (x*y)) + Additive.ofMul (u.app s 1) -
    (Additive.ofMul (u.app s x) + Additive.ofMul (u.app s y))) = _
  rw [map_sub,map_add,map_add]
  have h (z : T ⟶ E.total) : restrictPoints F.total a (Additive.ofMul (u.app s z)) =
      Additive.ofMul (u.app (a ≫ s) (a ≫ z)) := congrArg Additive.ofMul (u.natural a s z)
  rw [h,h,h,h,MonObj.comp_mul,MonObj.comp_one]
  rfl

theorem defectProj (s : T ⟶ Over.mk (fieldSpecMap K L)) (x y : T ⟶ E.total) :
    u.defect s x y ≫ F.projection = 1 := by
  apply Additive.ofMul.injective
  change F.project T (Additive.ofMul (u.app s (x*y)) + Additive.ofMul (u.app s 1) -
    (Additive.ofMul (u.app s x) + Additive.ofMul (u.app s y))) = 0
  have h (z : T ⟶ E.total) : F.project T (Additive.ofMul (u.app s z)) =
      E.project T (Additive.ofMul z) := congrArg Additive.ofMul (u.proj s z)
  rw [map_sub,map_add,map_add,h,h,h,h]
  change E.project T (Additive.ofMul x + Additive.ofMul y) + E.project T 0 - _ = 0
  rw [map_add,map_zero,add_zero,sub_self]

theorem defectOne (s : T ⟶ Over.mk (fieldSpecMap K L)) : u.defect s 1 1 = 1 := by
  unfold defect
  rw [one_mul,sub_self]
  rfl

theorem defectFiber (hd : E.degree = 1) {s : T ⟶ Over.mk (fieldSpecMap K L)}
    {x y z w : T ⟶ E.total} (hx : x ≫ E.projection = z ≫ E.projection)
    (hy : y ≫ E.projection = w ≫ E.projection) : u.defect s x y = u.defect s z w := by
  have diff (m n : T ⟶ E.total) (h : m ≫ E.projection = n ≫ E.projection) :
      ∃ a : Γ(T.left,⊤), m = n * (E.kernel T (fun _ => a)).toMul := by
    have hk : Additive.ofMul m - Additive.ofMul n ∈ (E.project T).ker := by
      rw [AddMonoidHom.mem_ker,map_sub]
      change Additive.ofMul (m ≫ E.projection) - Additive.ofMul (n ≫ E.projection) = 0
      rw [h,sub_self]
    rw [E.project_kernel] at hk
    obtain ⟨v,hv⟩ := hk
    let i : Fin E.degree := ⟨0,by omega⟩
    have hi : v = fun _ => v i := by
      funext j
      exact congrArg v (Fin.ext (by omega))
    refine ⟨v i,?_⟩
    apply Additive.ofMul.injective
    change Additive.ofMul m = Additive.ofMul n + E.kernel T (fun _ => v i)
    rw [← hi,hv]
    abel
  obtain ⟨a,rfl⟩ := diff x z hx
  obtain ⟨c,rfl⟩ := diff y w hy
  have eq (m n : T ⟶ F.total) : Additive.ofMul (m*n) = Additive.ofMul m + Additive.ofMul n := rfl
  unfold defect
  rw [mul_mul_mul_comm z _ w _,← mul_assoc,u.shift,u.shift,u.shift,u.shift]
  apply congrArg Additive.toMul
  simp only [eq]
  abel
end ActualBostTranslation
end
end Q484.HeightFull
