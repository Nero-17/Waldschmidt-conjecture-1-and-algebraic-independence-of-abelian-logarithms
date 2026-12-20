import Q484.Geometry.ProperFunctions
import Q484.Curve.MixedExistence
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem vectorProductConstant {K : Type} [Field K] (A : AbelianVariety K)
    (x : Γ((A.variety ⨯ A.variety).left, ⊤)) :
    ∃ k : K, x = baseConstant (A.variety ⨯ A.variety) k := by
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
  obtain ⟨k,hk⟩ := P.global_constant (q.left.appTop x)
  refine ⟨k,?_⟩
  have e := congrArg (fun y => r.left.appTop y) hk
  change (r.left ≫ q.left).appTop x = (r.left ≫ P.variety.hom).appTop
    ((Scheme.ΓSpecIso (.of K)).inv k) at e
  have hleft : r.left ≫ q.left = 𝟙 _ := congrArg (fun f => f.left) hr
  have hw : r.left ≫ P.variety.hom = (A.variety ⨯ A.variety).hom := Over.w r
  rw [hleft,hw] at e
  exact e

#print axioms vectorProductConstant
end Q484.HeightFull


