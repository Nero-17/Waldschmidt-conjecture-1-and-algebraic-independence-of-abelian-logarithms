import Q484.HeightFull.ActualBostArrowConstant
import Q484.Curve.MixedExistence
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem actualBostArrowAddConstant {K : Type} [Field K] [CharZero K]
    (A : AbelianVariety K) (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (x : Γ((actualArrowTest L (A.variety ⨯ A.variety)).left, ⊤)) :
    ∃ k : L, x = (actualArrowSecond L (A.variety ⨯ A.variety)).left.appTop
      ((Scheme.ΓSpecIso (.of L)).inv k) := by
  obtain ⟨P,π,hπ,⟨lim⟩⟩ := Q484.Curve.existsAbelianFamily (fun _ : Bool => A)
  let q := prod.lift (π false) (π true)
  let pair : Bool → (A.variety ⨯ A.variety ⟶ A.variety) :=
    fun i => if i then prod.snd else prod.fst
  let r := Fan.IsLimit.lift lim pair
  have hr : r ≫ q = 𝟙 (A.variety ⨯ A.variety) := by
    apply prod.hom_ext
    · rw [Category.assoc,Category.id_comp]
      unfold q
      rw [prod.lift_fst]
      exact Fan.IsLimit.fac lim pair false
    · rw [Category.assoc,Category.id_comp]
      unfold q
      rw [prod.lift_snd]
      exact Fan.IsLimit.fac lim pair true
  let T := A.variety ⨯ A.variety
  let g := fieldSpecMap K L
  let u : pullback P.variety.hom g ⟶ pullback T.hom g :=
    pullback.lift (pullback.fst _ _ ≫ q.left) (pullback.snd _ _)
      (by rw [Category.assoc, show q.left ≫ T.hom = P.variety.hom from Over.w q, pullback.condition])
  let v : pullback T.hom g ⟶ pullback P.variety.hom g :=
    pullback.lift (pullback.fst _ _ ≫ r.left) (pullback.snd _ _)
      (by rw [Category.assoc, show r.left ≫ P.variety.hom = T.hom from Over.w r, pullback.condition])
  have hleft : r.left ≫ q.left = 𝟙 _ := congrArg (fun f => f.left) hr
  have h : v ≫ u = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, u, v, pullback.lift_fst, pullback.lift_fst_assoc,
        hleft, Category.comp_id, Category.id_comp]
      exact Category.comp_id _
    · simp only [Category.assoc, u, v, pullback.lift_snd, Category.id_comp]
  obtain ⟨k,hk⟩ := actualBostArrowConstant P L (u.appTop x)
  refine ⟨k,?_⟩
  have e := congrArg (fun y => v.appTop y) hk
  change (v ≫ u).appTop x = (v ≫ pullback.snd P.variety.hom g).appTop
    ((Scheme.ΓSpecIso (.of L)).inv k) at e
  rw [h, show v ≫ pullback.snd P.variety.hom g = pullback.snd T.hom g from
    pullback.lift_snd _ _ _] at e
  exact e

#print axioms actualBostArrowAddConstant
end Q484.HeightFull

