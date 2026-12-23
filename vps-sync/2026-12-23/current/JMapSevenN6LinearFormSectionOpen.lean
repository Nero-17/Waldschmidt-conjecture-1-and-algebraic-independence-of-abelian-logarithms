import JMapSevenN6LinearFormChartEvaluation
import JMapSevenN6LinearSectionRestriction

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry
namespace Q484.Projection
open ProjectiveChart
open scoped Classical
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {K I : Type} [Field K] [Fintype I]

private theorem n6MoveLinearSum (Y : Over (Spec (.of K))) (L : Y.left.Modules)
    (s l : Γ(L,⊤)) (e : Y.left ⟶ space I K) (j : I) (c : I → K)
    (W : Y.left.Opens) (hd : e ⁻¹ᵁ U K j = W) (b : I → Γ(Y.left,W))
    (hb : ∀ k, e.appLE (U K j) W hd.ge (sectionEquiv K j (ratio K j k)) = b k)
    (P : Y.left.Opens)
    (hs : (∑ k, algebraMap K Γ(Y.left,W) (c k) * b k) • n6SectionValue L s W =
      n6SectionValue L l W)
    (ho : Y.left.basicOpen (∑ k, algebraMap K Γ(Y.left,W) (c k) * b k) = W ⊓ P) :
    let D := e ⁻¹ᵁ U K j
    let a := ∑ k, algebraMap K Γ(Y.left,D) (c k) *
      e.app (U K j) (sectionEquiv K j (ratio K j k))
    a • n6SectionValue L s D = n6SectionValue L l D ∧ Y.left.basicOpen a = D ⊓ P := by
  subst W
  have h : (fun k => e.app (U K j) (sectionEquiv K j (ratio K j k))) = b := by
    funext k
    simpa only [Scheme.Hom.appLE_eq_app] using hb k
  subst b
  exact ⟨hs,ho⟩

theorem n6LinearFormSectionOpen (Y : Over (Spec (.of K))) (L : Y.left.Modules)
    (t : I → Γ(L,⊤)) (e : Y.left ⟶ space I K) (he : e ≫ projection I K = Y.hom)
    (charts : ∀ j, ∃ hd : e ⁻¹ᵁ U K j = n6SectionStalkOpen L (t j), ∀ k,
      e.appLE (U K j) (n6SectionStalkOpen L (t j)) hd.ge
        (sectionEquiv K j (ratio K j k)) = n6SectionRatio L t j k)
    (p : MvPolynomial I K) (hp : p ∈ grading I K 1) :
    let c := fun k => p.coeff (Finsupp.single k 1)
    let l := n6LinearSection Y L t c
    e ⁻¹ᵁ Proj.basicOpen (grading I K) p = n6SectionStalkOpen L l ∧
    (∀ j, let D := e ⁻¹ᵁ U K j
          n6LocalRatio e (X j) p (degree_X K j) hp • n6SectionValue L (t j) D =
            n6SectionValue L l D) ∧
    (∀ i, p = X i → l = t i) := by
  intro c l
  obtain ⟨b,hb,_,ev⟩ := n6LinearFormChartEvaluation Y e he p hp
  have hbc : b = c := funext hb
  subst b
  have localData (j : I) :
      let D := e ⁻¹ᵁ U K j
      n6LocalRatio e (X j) p (degree_X K j) hp • n6SectionValue L (t j) D =
        n6SectionValue L l D ∧
      D ⊓ (e ⁻¹ᵁ Proj.basicOpen (grading I K) p) = D ⊓ n6SectionStalkOpen L l := by
    obtain ⟨hd,hk⟩ := charts j
    have hr := (n6LinearSectionRestriction Y L t c j).2
    have heq : Fintype.ofFinite I = (inferInstance : Fintype I) := Subsingleton.elim _ _
    rw [heq] at hr
    have moved := n6MoveLinearSum Y L (t j) l e j c _ hd (n6SectionRatio L t j) hk
      (n6SectionStalkOpen L l) hr.1 hr.2
    dsimp only
    rw [← (ev j).2, (ev j).1]
    exact moved
  refine ⟨?_, fun j => (localData j).1, ?_⟩
  · ext x
    have hx : e x ∈ ⨆ j : I, U K j := by rw [ProjectiveChart.cover]; trivial
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have hd : x ∈ e ⁻¹ᵁ U K j := hj
    have iff := Set.ext_iff.mp (congrArg (fun W : Y.left.Opens => (W : Set Y.left))
      (localData j).2) x
    exact ⟨fun h => (iff.mp ⟨hd,h⟩).2, fun h => (iff.mpr ⟨hd,h⟩).2⟩
  · intro i hi
    have hc : c = fun k => if k = i then 1 else 0 := by
      funext k
      dsimp [c]
      rw [hi,coeff_X]
      by_cases h : k = i
      · subst k; simp
      · have hn : Finsupp.single i (1:ℕ) ≠ Finsupp.single k 1 :=
          fun eq => h (Finsupp.single_left_injective one_ne_zero eq).symm
        rw [if_neg hn, if_neg h]
    exact (congrArg (n6LinearSection Y L t) hc).trans (n6LinearSectionUnit Y L t i)

#print axioms n6LinearFormSectionOpen
end Q484.Projection
