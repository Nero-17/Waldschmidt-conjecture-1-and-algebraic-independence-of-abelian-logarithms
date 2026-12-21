import JActualMilneEnergy
import JActualMilneInnerApprox
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.ChartFull
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

def milneChartMean {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)) : Prop :=
  let U := emb ⁻¹ᵁ U K i
  let hU := (affine_U K i).preimage emb
  let coord := fun k => q (X k)
  let g := Module.finrank K (lieSpace A.variety A.origin)
  emb ≫ projection (Fin r) K = A.variety.hom →
  (∀ p, q p = emb.app (ProjectiveChart.U K i) (chartEquiv K i p)) →
  Nonempty (Γ(A.variety.left,U) →ₐ[K] ℂ) →
  ∀ (hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,U))))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι)
    {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
    complexExponential E exp → Function.Surjective exp →
    (∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
    let f := fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ)
    (∀ m, regularAnalytic (f m)) → growth19 coord f →
    ∃ (c : ℕ) (A₁ B₁ C₁ K₁ D ρ : ℝ), 0 ≤ A₁ ∧ 1 ≤ B₁ ∧ 0 ≤ C₁ ∧ 0 < K₁ ∧ 0 ≤ D ∧ 0 < ρ ∧
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop,
      ∀ (m : Fin n → ℤ) (L : ℝ), m ≠ 0 → 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
      let eta := (R j ^ b)⁻¹
      let G := Real.exp (D * L * (eta ^ c)⁻¹)
      ∃ (W V U₀ : ℝ) (a : Γ(A.variety.left,U) ⊗[K] ℂ),
        0 ≤ W ∧ W ≤ A₁ * eta⁻¹ * (2 * eta) ^ M j * G ∧
        0 ≤ V ∧ V ≤ (Real.sqrt (K₁ * M j))⁻¹ * W ∧ 0 ≤ U₀ ∧ U₀ ≤ B₁ * G ∧
        (∀ φ, 4 * eta ≤ ‖frame coord φ‖ →
          ‖(f m φ - chartEval φ a) * frame coord φ ^ M j‖ ^ 2 *
            (ρ / M j) ^ (2*g) ≤ C₁ ^ 2 * V ^ 2) ∧
        ∀ φ, ‖chartEval φ a * frame coord φ ^ M j‖ ^ 2 *
          (ρ / M j) ^ (2*g) ≤ C₁ ^ 2 * (U₀ + V) ^ 2

theorem milneInnerOfChartMean {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)) (mean : milneChartMean E emb i q) : milneInnerApproximation E emb i q := by
  unfold milneInnerApproximation
  intro U' hU coord g hu hq hn hbase s hs n e exp he surj ker f reg growth
  obtain ⟨c,A₁,B₁,C₁,K₁,D,ρ,hA,hB,hC,hK,hD,hρ,ev⟩ :=
    mean hu hq hn hbase s hs e exp he surj ker reg growth
  refine ⟨c,A₁,B₁,max 1 (C₁ / ρ ^ g),K₁,D,hA,hB,le_max_left _ _,hK,hD,?_⟩
  filter_upwards [ev] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM,hM.eventually (eventually_gt_atTop (0 : ℝ))] with j hj hm
  have hMj : 0 < (M j : ℝ) := by
    by_contra! hbad
    have hz := le_antisymm hbad (Nat.cast_nonneg (M j) : (0 : ℝ) ≤ _)
    change 0 < (M j : ℝ) * (R j ^ b)⁻¹ at hm
    rw [hz,zero_mul] at hm
    exact lt_irrefl _ hm
  intro m L hz hL hfreq eta G
  obtain ⟨W,V,U₀,a,hw₀,hw,hv₀,hv,hu₀,hu',hin,hg⟩ := hj m L hz hL hfreq
  refine ⟨W,V,U₀,a,hw₀,hw,hv,hu',?_,?_⟩
  · intro φ hφ
    exact (milneMeanEstimate hρ hMj hC hv₀ (hin φ hφ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg hMj.le g)) hv₀)
  · intro φ
    exact (milneMeanEstimate hρ hMj hC (add_nonneg hu₀ hv₀) (hg φ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg hMj.le g)) (add_nonneg hu₀ hv₀))

end Q484.ChartFull
