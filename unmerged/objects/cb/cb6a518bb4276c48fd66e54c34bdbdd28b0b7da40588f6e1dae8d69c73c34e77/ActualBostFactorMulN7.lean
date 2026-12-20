import Q484.HeightFull.ActualBostFactorRelN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]
  {U : VectorExtension (actualBostGeomBaseN7 A L)} {E F : VectorExtension A}
  (p : ActualBostTestArrowN7 U E) (q : ActualBostTestArrowN7 U F)
  (hd : E.degree = 1) (a : Fin F.degree → L)
  {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))

theorem actualBostFactorMulN7 {x x' : T ⟶ E.total} {y y' : T ⟶ F.total}
    (h : actualBostFactorRelN7 p q a hd s x y)
    (h' : actualBostFactorRelN7 p q a hd s x' y') :
    actualBostFactorRelN7 p q a hd s (x*x') (y*y') := by
  obtain ⟨u,w,hx,hy⟩ := h
  obtain ⟨v,r,hx',hy'⟩ := h'
  refine ⟨u*v,w+r,?_,?_⟩
  · rw [p.mul,map_add]
    change Additive.ofMul x + Additive.ofMul x' =
      (Additive.ofMul (p.app s u) + Additive.ofMul (p.app s v)) + _
    rw [hx,hx']
    abel
  · have e : (fun j => (w+r) ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) =
        (fun j => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) +
        (fun j => r ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) := by
      funext j
      exact add_mul _ _ _
    rw [q.mul,e,map_add]
    change Additive.ofMul y + Additive.ofMul y' =
      (Additive.ofMul (q.app s u) + Additive.ofMul (q.app s v)) + _
    rw [hy,hy']
    abel

theorem actualBostFactorKernelN7 (z : Γ(T.left,⊤)) :
    actualBostFactorRelN7 p q a hd s (E.kernel T (fun _ => z)).toMul
      (F.kernel T (fun j => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j)))).toMul := by
  have hp : p.app s 1 = 1 := by
    have h := p.mul s 1 1
    rw [one_mul] at h
    exact mul_left_cancel ((mul_one (p.app s 1)).trans h) |>.symm
  have hq : q.app s 1 = 1 := by
    have h := q.mul s 1 1
    rw [one_mul] at h
    exact mul_left_cancel ((mul_one (q.app s 1)).trans h) |>.symm
  refine ⟨1,fun _ => z,?_,?_⟩
  · rw [hp]
    exact (zero_add _).symm
  · rw [hq]
    exact (zero_add _).symm

#print axioms actualBostFactorMulN7
#print axioms actualBostFactorKernelN7
end Q484.HeightFull
