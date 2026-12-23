import JMapSevenN6ChartRatioValue
import JMapSevenN6SectionStalkBasis

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

variable {I K : Type} [Field K] {Y : Scheme.{0}}

private theorem n6DescentValue (e : Y ⟶ space I K) (j : I)
    (W : Y.Opens) (hw : W ≤ e ⁻¹ᵁ U K j)
    (u : W.toScheme ⟶ space I K) (hu : u = W.ι ≫ e)
    (hj : u ⁻¹ᵁ U K j = ⊤) (p : MvPolynomial I K) (hp : p ∈ grading I K 1) :
    homValue u j hj p =
      W.ι.appLE W ⊤ W.ι_preimage_self.ge (Y.presheaf.map (homOfLE hw).op
        (n6LocalRatio e (X j) p (degree_X K j) hp)) := by
  subst u
  rw [n6LocalRatio_specialize]
  change (W.ι ≫ e).appLE (U K j) ⊤ hj.ge (chartEquiv K j (specialize K j p)) = _
  rw [Scheme.Hom.comp_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
  all_goals rfl

private theorem n6DescentRestrict {V W : Y.Opens} (hw : W ≤ V) (r : Γ(Y,V)) :
    (Y.homOfLE hw).appTop (V.ι.appLE V ⊤ V.ι_preimage_self.ge r) =
      W.ι.appLE W ⊤ W.ι_preimage_self.ge (Y.presheaf.map (homOfLE hw).op r) := by
  rw [Scheme.homOfLE_appTop, Scheme.Opens.ι_appLE, Scheme.Opens.ι_appLE,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp]
  all_goals rfl

private theorem n6DescentProduct (e : Y ⟶ space I K) [IsClosedImmersion e]
    (p q : MvPolynomial I K) (hp : p ∈ grading I K 1) (hq : q ∈ grading I K 1)
    (j : I) (W : Y.Opens) (hd : W ≤ e ⁻¹ᵁ U K j)
    (hv : W ≤ e ⁻¹ᵁ Proj.basicOpen (grading I K) p) :
    Y.presheaf.map (homOfLE hd).op (n6LocalRatio e (X j) p (degree_X K j) hp) *
      Y.presheaf.map (homOfLE hv).op (n6LocalRatio e p q hp hq) =
    Y.presheaf.map (homOfLE hd).op (n6LocalRatio e (X j) q (degree_X K j) hq) := by
  let V := e ⁻¹ᵁ Proj.basicOpen (grading I K) p
  let s : Option (Fin 1) → MvPolynomial I K := fun a => match a with
    | none => p
    | some _ => q
  have hs : ∀ a, s a ∈ grading I K 1 := by
    intro a
    cases a
    · exact hp
    · exact hq
  let u := Y.homOfLE hv ≫ V.ι ≫ e
  have hu : u = W.ι ≫ e := Scheme.homOfLE_ι_assoc Y hv e
  have hj : u ⁻¹ᵁ U K j = ⊤ := by
    rw [hu, Scheme.Hom.comp_preimage]
    apply top_unique
    intro x _
    exact hd x.property
  have eq := (n6_chart_ratio_value e s hs).1 none W.toScheme (Y.homOfLE hv) j hj (some 0)
  change homValue u j hj p * (Y.homOfLE hv).appTop
    (V.ι.appLE V ⊤ V.ι_preimage_self.ge (n6LocalRatio e p q hp hq)) =
      homValue u j hj q at eq
  rw [n6DescentValue e j W hd u hu hj p hp, n6DescentValue e j W hd u hu hj q hq,
    n6DescentRestrict hv] at eq
  apply (ConcreteCategory.bijective_of_isIso (W.ι.appLE W ⊤ W.ι_preimage_self.ge)).1
  rw [map_mul]
  exact eq

theorem n6SectionRatioDescent (e : Y ⟶ space I K) [IsClosedImmersion e]
    (L : Y.Modules) (p q : MvPolynomial I K)
    (hp : p ∈ grading I K 1) (hq : q ∈ grading I K 1)
    (l h : Γ(L,⊤)) (t : I → Γ(L,⊤))
    (localRep : ∀ j, let D := e ⁻¹ᵁ U K j;
                     n6LocalRatio e (X j) p (degree_X K j) hp • n6SectionValue L (t j) D =
                       n6SectionValue L l D ∧
                     n6LocalRatio e (X j) q (degree_X K j) hq • n6SectionValue L (t j) D =
                       n6SectionValue L h D) :
    let V := e ⁻¹ᵁ Proj.basicOpen (grading I K) p
    n6LocalRatio e p q hp hq • n6SectionValue L l V = n6SectionValue L h V := by
  intro V
  let D := fun j => e ⁻¹ᵁ U K j
  let W := fun j => V ⊓ D j
  have cov : V ≤ iSup W := by
    intro x hx
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show e x ∈ ⨆ j : I, U K j by rw [ProjectiveChart.cover]; trivial)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hx,hj⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (n6SectionModuleAb L) W V
    (fun j => homOfLE (show W j ≤ V from inf_le_left)) cov _ _ ?_
  intro j
  have hv : W j ≤ V := inf_le_left
  have hd : W j ≤ D j := inf_le_right
  have a := congrArg (L.presheaf.map (homOfLE hd).op) (localRep j).1
  have b := congrArg (L.presheaf.map (homOfLE hd).op) (localRep j).2
  rw [n6SectionMul_res, n6SectionValue_res] at a b
  change L.presheaf.map (homOfLE hv).op
    (n6LocalRatio e p q hp hq • n6SectionValue L l V) =
    L.presheaf.map (homOfLE hv).op (n6SectionValue L h V)
  rw [n6SectionMul_res, n6SectionValue_res, ← a, ← b, ← mul_smul, mul_comm,
    n6DescentProduct e p q hp hq j (W j) hd hv]

end
end Q484.Projection
