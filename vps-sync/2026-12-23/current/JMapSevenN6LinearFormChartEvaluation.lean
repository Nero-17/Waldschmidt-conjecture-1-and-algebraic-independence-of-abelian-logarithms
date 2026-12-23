import JMapSevenN6ChartLocalLinearRatios
import Q484.Geometry.AffineEval
import Q484.Projection.ProjectiveChartConstants
import Q484.Projection.Divisor

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry
namespace Q484.Projection
open ProjectiveChart
open scoped Classical
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {I K : Type} [Field K]

private theorem n6FormExpansion [Fintype I] (p : MvPolynomial I K) (hp : p.IsHomogeneous 1) :
    p = ∑ k, C (p.coeff (Finsupp.single k 1)) * X k := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  by_cases h : ∃ j, m = Finsupp.single j 1
  · obtain ⟨j,rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : Finsupp.single b (1 : ℕ) ≠ Finsupp.single j 1 :=
        fun e => hbj (Finsupp.single_left_injective one_ne_zero e)
      rw [if_neg hne, mul_zero]
    · simp
  · have hz : p.coeff m = 0 := by
      by_contra hh
      have hd : m.degree = 1 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hp hh
      exact h ((Finsupp.sum_eq_one_iff m).mp hd)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (show Finsupp.single b (1 : ℕ) ≠ m from fun eq => h ⟨b,eq.symm⟩), mul_zero]

private theorem n6RingSum [Fintype I] {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (u v : I → A) (b x : I → R)
    (hu : ∀ k, f (u k) = b k) (hv : ∀ k, f (v k) = x k) :
    f (∑ k, u k * v k) = ∑ k, b k * x k := by
  refine (_root_.map_sum f (fun k => u k * v k) (Finset.univ : Finset I)).trans ?_
  refine Finset.sum_congr rfl ?_
  intro k _
  exact (map_mul f (u k) (v k)).trans (congrArg₂ (· * ·) (hu k) (hv k))

private theorem n6EvaluateSum [Fintype I] {R : Type} [CommRing R]
    (f : MvPolynomial I K →+* R) (c : I → K) (p : MvPolynomial I K)
    (form : p = ∑ k, C (c k) * X k) (b : K → R) (x : I → R)
    (hc : ∀ a, f (C a) = b a) (hx : ∀ k, f (X k) = x k) :
    f p = ∑ k, b (c k) * x k := by
  exact (congrArg (fun q => f q) form).trans
    (n6RingSum f (fun k => C (c k)) (fun k => X k) (fun k => b (c k)) x
      (fun k => hc (c k)) hx)

private theorem n6ScalarPull {Z : Scheme.{0}} (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ Z) (g : Z ⟶ Spec (.of K)) (he : e ≫ g = Y.hom)
    (V : Z.Opens) (hV : IsAffineOpen V) (b : K →+* Γ(Z,V))
    (hb : hV.fromSpec ≫ g = Spec.map (CommRingCat.ofHom b)) (a : K) :
    e.app V (b a) = algebraMap K Γ(Y.left,e ⁻¹ᵁ V) a := by
  have h : CommRingCat.ofHom b =
      (Scheme.ΓSpecIso (.of K)).inv ≫ g.appLE ⊤ V (by simp) := by
    apply Spec.map_injective
    exact hb.symm.trans (sectionAlgebra_fromSpec (A := Over.mk g) V hV)
  have hc : g.appLE ⊤ V (by simp) ≫ e.app V =
      Y.hom.appLE ⊤ (e ⁻¹ᵁ V) (by simp) := by
    have hcomp := Scheme.Hom.appLE_comp_appLE e g ⊤ V (e ⁻¹ᵁ V) (by simp) le_rfl
    simp only [Scheme.Hom.appLE_eq_app,he] at hcomp
    exact hcomp
  have eq : CommRingCat.ofHom b ≫ e.app V =
      (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appLE ⊤ (e ⁻¹ᵁ V) (by simp) := by
    rw [h,Category.assoc,hc]
  exact ConcreteCategory.congr_hom eq a

private theorem n6SpecializedCoord (j k : I) :
    chartEquiv K j (specialize K j (X k)) = sectionEquiv K j (ratio K j k) := by
  by_cases h : k = j
  · subst k
    rw [specialize_self,map_one,ratio_diag,map_one]
  · rw [specialize,eval₂Hom_X',dif_neg h]
    exact chartEquiv_X K j ⟨k,h⟩

private theorem n6RatioOpen {Z : Scheme.{0}} (e : Z ⟶ space I K)
    (j : I) (p : MvPolynomial I K) (hp : p ∈ grading I K 1) :
    Z.basicOpen (n6LocalRatio e (X j) p (degree_X K j) hp) =
      (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ Proj.basicOpen (grading I K) p) := by
  rw [n6LocalRatio_specialize,← Scheme.preimage_basicOpen,
    ← basicOpen_specialize K j p (show p.IsHomogeneous 1 from hp),Proj.basicOpen_mul] <;> rfl

private theorem n6RatioValue [Fintype I] (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space I K) (he : e ≫ projection I K = Y.hom)
    (j : I) (p : MvPolynomial I K) (hp : p ∈ grading I K 1)
    (c : I → K) (form : p = ∑ k, C (c k) * X k) :
    n6LocalRatio e (X j) p (degree_X K j) hp =
      ∑ k, algebraMap K Γ(Y.left,e ⁻¹ᵁ U K j) (c k) *
        e.app (U K j) (sectionEquiv K j (ratio K j k)) := by
  rw [n6LocalRatio_specialize]
  let f := (e.app (U K j)).hom.comp ((chartEquiv K j).toRingHom.comp (specialize K j))
  refine n6EvaluateSum f c p form (algebraMap K Γ(Y.left,e ⁻¹ᵁ U K j))
    (fun k => e.app (U K j) (sectionEquiv K j (ratio K j k))) ?_ ?_
  · intro a
    change e.app (U K j) (chartEquiv K j (specialize K j (C a))) = _
    have hs : specialize K j (C a) = C a := by simp [specialize]
    rw [hs]
    exact n6ScalarPull Y e (projection I K) he (U K j) (affine_U K j)
      ((chartEquiv K j).toRingHom.comp C)
      ((Category.assoc (affine_U K j).isoSpec.inv (U K j).ι (projection I K)).trans (chart_projection K j)) a
  · intro k
    exact congrArg (e.app (U K j)) (n6SpecializedCoord (K := K) j k)

theorem n6LinearFormChartEvaluation [Fintype I] (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space I K) (he : e ≫ projection I K = Y.hom)
    (p : MvPolynomial I K) (hp : p ∈ grading I K 1) :
    ∃ c : I → K, (∀ k, c k = p.coeff (Finsupp.single k 1)) ∧
      p = ∑ k, C (c k) * X k ∧ ∀ j : I,
      n6LocalRatio e (X j) p (degree_X K j) hp =
        ∑ k, algebraMap K Γ(Y.left,e ⁻¹ᵁ U K j) (c k) *
          e.app (U K j) (sectionEquiv K j (ratio K j k)) ∧
      Y.left.basicOpen (n6LocalRatio e (X j) p (degree_X K j) hp) =
        (e ⁻¹ᵁ U K j) ⊓ (e ⁻¹ᵁ Proj.basicOpen (grading I K) p) := by
  let c := fun k => p.coeff (Finsupp.single k 1)
  have form : p = ∑ k, C (c k) * X k := n6FormExpansion p hp
  exact ⟨c,fun _ => rfl,form,fun j =>
    ⟨n6RatioValue Y e he j p hp c form,n6RatioOpen e j p hp⟩⟩

#print axioms n6LinearFormChartEvaluation
end Q484.Projection
