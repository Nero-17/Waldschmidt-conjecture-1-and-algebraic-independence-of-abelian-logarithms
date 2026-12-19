import Q484.HeightFull.ActualBostArrowAddDescend
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}

theorem actualBostArrowAddZero
    (hc : ∀ x : Γ((actualArrowTest L (A.variety ⨯ A.variety)).left,⊤), ∃ k : L,
      x = (actualArrowSecond L (A.variety ⨯ A.variety)).left.appTop ((Scheme.ΓSpecIso (.of L)).inv k))
    (hd : E.degree = 1) (u : ActualBostTranslation E F b)
    {T : Over (Spec (.of K))} (r : T ⟶ Over.mk (fieldSpecMap K L)) (x y : T ⟶ E.total) :
    u.defect r x y = 1 := by
  let B := A.variety ⨯ A.variety
  let W := actualArrowTest L B
  let s := actualArrowSecond L B
  let q := actualArrowFirst L B
  obtain ⟨d,hp,hd'⟩ := actualBostArrowAddDescend hd u s (q ≫ prod.fst) (q ≫ prod.snd)
  have hmem : Additive.ofMul d ∈ (F.kernel W).range := by
    apply (F.exactness W _).mp
    change Additive.ofMul (d ≫ F.projection) = 0
    rw [hp]
    rfl
  obtain ⟨v,hv⟩ := hmem
  choose k hk using fun i => hc (v i)
  have eq (m n : T ⟶ E.total) :
      Additive.ofMul (u.defect r m n) =
        F.kernel T (fun i => r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (k i))) := by
    let z : T ⟶ B := prod.lift (m ≫ E.projection) (n ≫ E.projection)
    have h : z.left ≫ B.hom = r.left ≫ fieldSpecMap K L := (Over.w z).trans (Over.w r).symm
    let a : T ⟶ W := Over.homMk (pullback.lift _ _ h) (by
      change pullback.lift _ _ h ≫ pullback.fst _ _ ≫ B.hom = T.hom
      rw [pullback.lift_fst_assoc,Over.w])
    have aq : a ≫ q = z := Over.OverMorphism.ext (pullback.lift_fst _ _ h)
    have ar : a ≫ s = r := Over.OverMorphism.ext (pullback.lift_snd _ _ h)
    have ha := hd' T a m n (by rw [← Category.assoc,aq]; exact (prod.lift_fst _ _).symm)
      (by rw [← Category.assoc,aq]; exact (prod.lift_snd _ _).symm)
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
  exact (Additive.ofMul.injective ((eq x y).trans (eq 1 1).symm)).trans (u.defectOne r)
end
end Q484.HeightFull
