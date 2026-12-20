import Q484.HeightFull.ActualBostArrowLinearDescend

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
theorem actualBostArrowLinearRigidOfConstant (hc : ∀ x : Γ((actualArrowTest L A.variety).left,⊤), ∃ k : L, x = (actualArrowSecond L A.variety).left.appTop ((Scheme.ΓSpecIso (.of L)).inv k)) (E : VectorExtension A) (hd : E.degree = 1)
    (F : VectorExtension A) (u z : ActualArrowOver E F L) (b : Fin F.degree → L)
    (hu : actualBostAll u b) (hz : actualBostAll z b) : u = z := by
  let W := actualArrowTest L A.variety
  let s := actualArrowSecond L A.variety
  let q := actualArrowFirst L A.variety
  obtain ⟨d,hp,hd'⟩ := actualBostDiffDescend hd u z b hu hz s q
  have hmem : Additive.ofMul d ∈ (F.kernel W).range := by
    apply (F.exactness W _).mp
    change Additive.ofMul (d ≫ F.projection) = 0
    rw [hp]
    rfl
  obtain ⟨v,hv⟩ := hmem
  choose k hk using fun i => hc (v i)
  have eq (T : Over (Spec (.of K))) (r : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
      actualBostDiff u z r (Additive.ofMul x) =
        F.kernel T (fun i => r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (k i))) := by
    let y := x ≫ E.projection
    have h : y.left ≫ A.variety.hom = r.left ≫ fieldSpecMap K L := (Over.w y).trans (Over.w r).symm
    let a : T ⟶ W := Over.homMk (pullback.lift _ _ h) (by
      change pullback.lift _ _ h ≫ pullback.fst _ _ ≫ A.variety.hom = T.hom
      rw [pullback.lift_fst_assoc,Over.w])
    have aq : a ≫ q = y := Over.OverMorphism.ext (pullback.lift_fst _ _ h)
    have ar : a ≫ s = r := Over.OverMorphism.ext (pullback.lift_snd _ _ h)
    have ha := hd' T a x aq.symm
    rw [ar] at ha
    have hn := F.natural a v
    rw [hv] at hn
    change Additive.ofMul (a ≫ d) = _ at hn
    rw [ha] at hn
    refine hn.trans ?_
    apply congrArg (F.kernel T)
    funext i
    have har : a.left ≫ s.left = r.left := congrArg (fun m => m.left) ar
    rw [hk i,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop]
    exact congrArg (fun m => m.appTop ((Scheme.ΓSpecIso (.of L)).inv (k i))) har
  have same : @u.app = @z.app := by
    funext T r x
    have h := (eq T r x).trans (eq T r 1).symm
    change actualBostDiff u z r (Additive.ofMul x) = actualBostDiff u z r 0 at h
    rw [map_zero] at h
    change Additive.ofMul (u.app r x) - Additive.ofMul (z.app r x) = 0 at h
    exact Additive.ofMul.injective (sub_eq_zero.mp h)
  cases u
  cases z
  simp only at same
  cases same
  rfl
#print axioms actualBostArrowLinearRigidOfConstant
end Q484.HeightFull

