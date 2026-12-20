import Q484.HeightFull.ActualBostArrowAddZero

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}

namespace ActualBostTranslation
variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
def normalizeOfConstant (u : ActualBostTranslation E F b) (hd : E.degree = 1) (hc : ∀ x : Γ((actualArrowTest L (A.variety ⨯ A.variety)).left,⊤), ∃ k : L, x = (actualArrowSecond L (A.variety ⨯ A.variety)).left.appTop ((Scheme.ΓSpecIso (.of L)).inv k)) : ActualArrowOver E F L where
  app s x := (Additive.ofMul (u.app s x) - Additive.ofMul (u.app s 1)).toMul
  natural a s x := by
    have h := map_sub (restrictPoints F.total a) (Additive.ofMul (u.app s x)) (Additive.ofMul (u.app s 1))
    change _ = Additive.ofMul (a ≫ u.app s x) - Additive.ofMul (a ≫ u.app s 1) at h
    rw [u.natural,u.natural,MonObj.comp_one] at h
    exact congrArg Additive.toMul h
  mul s x y := by
    have h := congrArg Additive.ofMul (actualBostArrowAddZero hc hd u s x y)
    change Additive.ofMul (u.app s (x*y)) + Additive.ofMul (u.app s 1) -
      (Additive.ofMul (u.app s x) + Additive.ofMul (u.app s y)) = 0 at h
    apply Additive.ofMul.injective
    change Additive.ofMul (u.app s (x*y)) - Additive.ofMul (u.app s 1) =
      (Additive.ofMul (u.app s x) - Additive.ofMul (u.app s 1)) +
      (Additive.ofMul (u.app s y) - Additive.ofMul (u.app s 1))
    rw [show Additive.ofMul (u.app s (x*y)) =
      (Additive.ofMul (u.app s x) + Additive.ofMul (u.app s y)) - Additive.ofMul (u.app s 1)
      from eq_sub_iff_add_eq.mpr (sub_eq_zero.mp h)]
    abel
  proj {T} s x := by
    have h := map_sub (F.project T) (Additive.ofMul (u.app s x)) (Additive.ofMul (u.app s 1))
    change _ = Additive.ofMul (u.app s x ≫ F.projection) - Additive.ofMul (u.app s 1 ≫ F.projection) at h
    rw [u.proj,u.proj] at h
    have ho : Additive.ofMul ((1 : T ⟶ E.total) ≫ E.projection) = 0 := map_zero (E.project T)
    rw [ho,sub_zero] at h
    exact congrArg Additive.toMul h

theorem normalizeOfConstantKernel (u : ActualBostTranslation E F b) (hd : E.degree = 1) (hc : ∀ x : Γ((actualArrowTest L (A.variety ⨯ A.variety)).left,⊤), ∃ k : L, x = (actualArrowSecond L (A.variety ⨯ A.variety)).left.appTop ((Scheme.ΓSpecIso (.of L)).inv k))
    (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (a : Γ(T.left,⊤)) :
    Additive.ofMul ((u.normalizeOfConstant hd hc).app s (E.kernel T (fun _ => a)).toMul) =
      F.kernel T (fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) := by
  have h := u.shift s 1 a
  rw [one_mul] at h
  change Additive.ofMul (u.app s (E.kernel T (fun _ => a)).toMul) - Additive.ofMul (u.app s 1) = _
  rw [h]
  have eq (x y : T ⟶ F.total) : Additive.ofMul (x*y) = Additive.ofMul x + Additive.ofMul y := rfl
  rw [eq,add_sub_cancel_left]
  rfl
#print axioms normalizeOfConstantKernel
end ActualBostTranslation
end
end Q484.HeightFull

