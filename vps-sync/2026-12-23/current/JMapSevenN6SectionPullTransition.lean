import JMapSevenN6SectionRatioSystem

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private theorem n6PullOnOverlap {X S : Scheme.{0}} (D W : X.Opens)
    (h : W ≤ D) (a : S ⟶ D.toScheme) (f : S ⟶ X) (hf : f = a ≫ D.ι)
    (hw : ⊤ ≤ f ⁻¹ᵁ W) (s : Γ(X,D)) :
    f.appLE W ⊤ hw (X.presheaf.map (homOfLE h).op s) =
      a.appTop (D.ι.appLE D ⊤ D.ι_preimage_self.ge s) := by
  subst f
  have hcomp := Scheme.Hom.appLE_comp_appLE a D.ι D ⊤ ⊤ D.ι_preimage_self.ge
    (by rw [Scheme.Hom.preimage_top])
  have ht : a.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = a.appTop :=
    Scheme.Hom.appLE_eq_app a (U := ⊤)
  rw [ht] at hcomp
  exact (ConcreteCategory.congr_hom ((a ≫ D.ι).map_appLE hw (homOfLE h).op) s).trans
    (ConcreteCategory.congr_hom hcomp.symm s)

theorem n6SectionPullTransition {X : Scheme.{0}} (L : X.Modules) {I : Type}
    (t : I → Γ(L,⊤)) :
    let D := fun j => n6SectionStalkOpen L (t j)
    let R := fun j k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge
      (n6SectionRatio L t j k)
    ∀ (j k : I) (S : Scheme.{0}) (a : S ⟶ (D j).toScheme) (b : S ⟶ (D k).toScheme),
      a ≫ (D j).ι = b ≫ (D k).ι →
      (∀ l, a.appTop (R j k) * b.appTop (R k l) = a.appTop (R j l)) ∧
      a.appTop (R j k) * b.appTop (R k j) = 1 ∧
      b.appTop (R k j) * a.appTop (R j k) = 1 := by
  intro D R j k S a b same
  let f := a ≫ (D j).ι
  let W := D j ⊓ D k
  have hw : ⊤ ≤ f ⁻¹ᵁ W := by
    unfold W f
    rw [Scheme.Hom.preimage_inf]
    apply le_inf
    · rw [Scheme.Hom.comp_preimage, (D j).ι_preimage_self, Scheme.Hom.preimage_top]
    · rw [same, Scheme.Hom.comp_preimage, (D k).ι_preimage_self, Scheme.Hom.preimage_top]
  let F := (f.appLE W ⊤ hw).hom
  have hj : W ≤ D j := inf_le_left
  have hk : W ≤ D k := inf_le_right
  have left (l : I) : F (n6SectionRatioRes L t j l hj) = a.appTop (R j l) :=
    n6PullOnOverlap (D j) W hj a f rfl hw (n6SectionRatio L t j l)
  have right (l : I) : F (n6SectionRatioRes L t k l hk) = b.appTop (R k l) :=
    n6PullOnOverlap (D k) W hk b f same hw (n6SectionRatio L t k l)
  obtain ⟨_,inv,rev,mul⟩ := (n6SectionRatioSystem L t).2.2.2.1 j k W hj hk
  refine ⟨fun l => ?_,?_,?_⟩
  · rw [← left k,← right l,← left l,← map_mul,mul l]
  · rw [← left k,← right j,← map_mul,inv,map_one]
  · rw [← right j,← left k,← map_mul,rev,map_one]

#print axioms n6SectionPullTransition
end
end Q484.Projection
