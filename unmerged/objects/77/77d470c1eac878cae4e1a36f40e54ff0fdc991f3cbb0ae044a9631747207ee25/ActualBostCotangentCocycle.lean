import Q484.HeightFull.ActualBostCotangentQuot
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}
  {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))

theorem actualBostCotangentCocycle (u : ActualArrowOver E F L) (hu : actualBostAll u b)
    (x y : T ⟶ E.total) (r t : T ⟶ F.total)
    (z : Γ(T.left,⊤)) (d h k : Fin F.degree → Γ(T.left,⊤))
    (xy : x = y * (E.kernel T (fun _ => z)).toMul)
    (rt : r = t * (F.kernel T d).toMul)
    (xr : u.app s x = r * (F.kernel T h).toMul)
    (yt : u.app s y = t * (F.kernel T k).toMul) :
    d + h = k + (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) := by
  have e := xr.symm
  rw [xy,u.mul,yt,rt,mul_assoc,mul_assoc] at e
  apply F.faithful T
  rw [map_add,map_add,hu T s z]
  exact congrArg Additive.ofMul (mul_left_cancel e)

theorem actualBostCotangentClass
    {C H : Type*} [AddCommGroup C] [AddCommGroup H] [Module L C] [Module L H]
    (boundary : C →ₗ[L] H)
    (z : C) (d h k : Fin F.degree → C)
    (transition : ∀ i, d i + h i = k i + b i • z)
    (coboundary : ∀ i, boundary (h i - k i) = 0) :
    (fun i => boundary (d i)) = fun i => b i • boundary z := by
  funext i
  have e := congrArg boundary (transition i)
  rw [map_add,map_add,map_smul] at e
  have h' : boundary (h i) = boundary (k i) := sub_eq_zero.mp (by rw [← map_sub,coboundary])
  rw [h',add_comm (boundary (k i))] at e
  exact add_right_cancel e

#print axioms actualBostCotangentCocycle
#print axioms actualBostCotangentClass
end Q484.HeightFull
