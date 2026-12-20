import Q484.HeightFull.ActualBostCotangentSingle
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {W T : Over (Spec (.of K))}

theorem actualBostCotangentPull (hd : E.degree = 1)
    (s : W ⟶ Over.mk (fieldSpecMap K L))
    (x y : W ⟶ E.total) (r t : W ⟶ F.total) (z : Γ(W.left,⊤))
    (xy : x = y * (E.kernel W (fun _ => z)).toMul)
    (rt : r = t * (F.kernel W (fun n => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul)
    (f : T ⟶ W) (v : Γ(T.left,⊤))
    (h : f ≫ x = (f ≫ y) * (E.kernel T (fun _ => v)).toMul) :
    f ≫ r = (f ≫ t) * (F.kernel T (fun n => v * (f ≫ s).left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul := by
  have hv : f.left.appTop z = v := by
    rw [xy,MonObj.comp_mul] at h
    have g := congrArg Additive.ofMul (mul_left_cancel h)
    have eq := (E.natural f (fun _ => z)).symm.trans g
    exact congrFun (E.faithful T eq) ⟨0,by omega⟩
  rw [rt,MonObj.comp_mul]
  apply congrArg (fun w => (f ≫ t) * Additive.toMul w)
  refine (F.natural f _).trans ?_
  apply congrArg (F.kernel T)
  funext n
  change f.left.appTop (z * _) = _ * (f.left ≫ s.left).appTop _
  rw [map_mul,hv,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]

#print axioms actualBostCotangentPull
end Q484.HeightFull
