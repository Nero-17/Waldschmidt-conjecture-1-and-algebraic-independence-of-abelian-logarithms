import JMapSevenN6OriginalCartierIdeal
import JMapSevenN6CommonChartPoleOrder
import JMapSevenN6PolynomialPoleOrder
import JMapSevenN6HyperplanePoleFamily
import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese Q484.Local Q484.PackSeven
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
noncomputable section

private def poleRestrictionAlg6 {K : Type} [Field K] (S : Over (Spec (.of K)))
    {V W : S.left.Opens} (h : W ≤ V) : Γ(S.left,V) →ₐ[K] Γ(S.left,W) where
  toRingHom := (poleRes6 h).hom
  commutes' a := by
    have he : S.hom.appLE ⊤ V (by simp) ≫ S.left.presheaf.map (homOfLE h).op =
        S.hom.appLE ⊤ W (by simp) := by
      rw [Scheme.Hom.appLE_map]
    exact ConcreteCategory.congr_hom he ((Scheme.ΓSpecIso (.of K)).inv a)

private theorem poleOnOriginalOpen6 {K J Z : Type} [Field K] [Finite J] [Finite Z]
    (A : AbelianVariety K) (F : A.variety.left ⟶ space J K) [IsClosedImmersion F]
    (c : J) {Y : Scheme.{0}} (j : Y ⟶ A.variety.left) [IsClosedImmersion j]
    (cut : HyperplaneCut F c j) (D : A.variety.left.Opens)
    (op : F ⁻¹ᵁ U K c = D) (ne : Nonempty D) (G : Z → Γ(A.variety.left,D)) :
    ∃ N : ℕ, ∀ (Q : MvPolynomial Z K) (d : ℕ), Q.totalDegree ≤ d →
      ∃! r : (k : J) → Γ(A.variety.left,F ⁻¹ᵁ U K k),
        r c = poleRes6 op.le (aeval G Q) ∧
          ∀ k l, poleMatch6 F k l (N*d) (r k) (r l) := by
  haveI := abelian_integral A
  have ne' : Nonempty (F ⁻¹ᵁ U K c) := by rw [op]; exact ne
  let τ := poleRestrictionAlg6 A.variety op.le
  let G' := fun z => τ (G z)
  obtain ⟨N,b,hb⟩ := n6CommonChartPoleOrder F c G'
  refine ⟨N, fun Q d hd => ?_⟩
  have trans : poleRes6 op.le (aeval G Q) = aeval G' Q :=
    MvPolynomial.comp_aeval_apply G τ Q
  rw [trans]
  apply (n6HyperplanePoleFamily F c j cut ne' (N*d) (aeval G' Q)).mp
  intro k
  let V := F ⁻¹ᵁ U K k
  let W := F ⁻¹ᵁ U K c
  let φ := poleRestrictionAlg6 A.variety (inf_le_left : V ⊓ W ≤ V)
  let ψ := poleRestrictionAlg6 A.variety (inf_le_right : V ⊓ W ≤ W)
  have step : ∀ z, φ (b k z) = φ (hyperplaneEq F k c) ^ N * ψ (G' z) := by
    intro z
    rw [← map_pow]
    exact hb k z
  obtain ⟨a,ha⟩ := n6PolynomialPoleOrder φ (hyperplaneEq F k c) (fun z => ψ (G' z))
    (b k) N step Q d hd
  rw [← MvPolynomial.comp_aeval_apply G' ψ Q] at ha
  exact ⟨a,ha⟩

theorem n6OriginalPolynomialPoleFamily {K I Z : Type} [Field K] [Finite I] [Finite Z]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I) (p : poly K i)
    (δ' : Γ(A.variety.left,e ⁻¹ᵁ U K i))
    (hδ : δ' = e.app (U K i) (chartEquiv K i p)) (hn : δ' ≠ 0)
    (G : Z → Γ(A.variety.left,A.variety.left.basicOpen δ')) :
    let d := p.totalDegree
    let H := MvPolynomial.X i * chartHomogenize i p d
    let D := A.variety.left.basicOpen δ'
    H.IsHomogeneous (d+1) ∧ specialize K i H = p ∧
    e ⁻¹ᵁ Proj.basicOpen (grading I K) H = D ∧
    ∃ f : space I K ⟶ space (Coord I) K, IsClosedImmersion (e ≫ f) ∧
      (e ≫ f) ≫ projection (Coord I) K = A.variety.hom ∧
      (∀ k, (U K k).ι ≫ f = fromChart K k (diag k) (chartMap H d k)) ∧
      (∀ k, f ⁻¹ᵁ U K k = Proj.basicOpen (grading I K) (forms H d k)) ∧
      ∃ op : (e ≫ f) ⁻¹ᵁ U K none = D,
      ∃ (E : Over (Spec (.of K))) (j : E ⟶ A.variety),
        EffectiveCartierImmersion j.left ∧ HyperplaneCut (e ≫ f) none j.left ∧
        Set.range j.left = (D : Set A.variety.left)ᶜ ∧
        (∀ k, ∀ b : Γ(A.variety.left,e ⁻¹ᵁ U K k), j.left.app (e ⁻¹ᵁ U K k) b = 0 ↔
          e.app (U K k) (chartEquiv K k (specialize K k H)) ∣ b) ∧
        (∀ b : Γ(A.variety.left,e ⁻¹ᵁ U K i), j.left.app (e ⁻¹ᵁ U K i) b = 0 ↔ δ' ∣ b) ∧
        ∃ N : ℕ, ∀ (Q : MvPolynomial Z K) (m : ℕ), Q.totalDegree ≤ m →
          ∃! r : (k : Coord I) → Γ(A.variety.left,(e ≫ f) ⁻¹ᵁ U K k),
            r none = poleRes6 op.le (aeval G Q) ∧
              ∀ k l, poleMatch6 (e ≫ f) k l (N*m) (r k) (r l) := by
  intro d H D
  obtain ⟨hh,hs,hD,f,hc,hf,chart,pre,op,E,j,hj,cut,ran,allCharts,orig⟩ :=
    n6OriginalCartierIdeal A e he i p δ' hδ hn
  haveI : IsClosedImmersion (e ≫ f) := hc
  haveI : IsClosedImmersion j.left := hj.1
  have inhabitedA : Nonempty A.variety.left := ⟨pointSupport A.variety A.origin⟩
  have denseD : Dense (D : Set A.variety.left) :=
    (dense_affine_basicOpen A ((affine_U K i).preimage e) δ' hn).2
  exact ⟨hh,hs,hD,f,hc,hf,chart,pre,op,E,j,hj,cut,ran,allCharts,orig,
    poleOnOriginalOpen6 A (e ≫ f) none j.left cut D op denseD.nonempty.to_subtype G⟩

#print axioms n6OriginalPolynomialPoleFamily
end
end Q484.Projection
