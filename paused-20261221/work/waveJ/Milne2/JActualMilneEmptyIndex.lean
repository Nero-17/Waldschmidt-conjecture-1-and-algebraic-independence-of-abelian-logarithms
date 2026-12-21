import JActualMilneZeroCut
import Q484.ChartFull.External
import Q484.Charts25.CutoffBounds
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.ChartFull
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

theorem milneZeroFrequencyChartCutoff {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)) :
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
    ∃ (c : ℕ) (A₁ B₁ C₁ K₁ D : ℝ), 0 ≤ A₁ ∧ 0 ≤ B₁ ∧ 0 ≤ C₁ ∧ 0 < K₁ ∧
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop,
      ∀ (m : Fin n → ℤ) (L : ℝ), m = 0 → 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
      let eta := (R j ^ b)⁻¹
      let G := Real.exp (D * L * (eta ^ c)⁻¹)
      ∃ (cut v : (Γ(A.variety.left,U) →ₐ[K] ℂ) → ℂ) (W V U₀ : ℝ),
        0 ≤ W ∧ W ≤ A₁ * eta⁻¹ * (2 * eta) ^ M j * G ∧
        V ≤ (Real.sqrt (K₁ * M j))⁻¹ * W ∧
        (∀ φ, 4 * eta ≤ ‖frame coord φ‖ → ‖v φ‖ ≤ C₁ * (M j : ℝ) ^ g * V) ∧
        U₀ ≤ B₁ * G ∧
        (∀ φ, 2 * eta ≤ ‖frame coord φ‖ → cut φ = 1) ∧
        ∃ a : Γ(A.variety.left,U) ⊗[K] ℂ,
          (∀ φ, chartEval φ a * frame coord φ ^ M j =
            cut φ * f m φ * frame coord φ ^ M j - v φ) ∧
          ∀ φ, ‖chartEval φ a * frame coord φ ^ M j‖ ≤ C₁ * (M j : ℝ) ^ g * (U₀ + V) := by
  intro U' hU coord g hu hq hn hbase s hs n e exp he surj ker f reg growth
  refine ⟨0,1,1,1,1,0,zero_le_one,zero_le_one,zero_le_one,zero_lt_one,?_⟩
  filter_upwards with b
  intro R M hR hM
  filter_upwards [hR.eventually (eventually_ge_atTop (1 : ℝ)),
    hM.eventually (eventually_ge_atTop (1 : ℝ))] with j hr hm
  intro m L hzero hL _
  have hpow : 1 ≤ R j ^ b := one_le_pow₀ hr
  have hi : 0 < (R j ^ b)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hpow)
  have hMj : 1 ≤ (M j : ℝ) := hm.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ hpow))
  subst m
  exact milneZeroCharacterCut coord e exp surj ker
    (fun φ => E.chartLiftPoint hU hbase s hs φ) (M j) g 0 _ 0 L hi le_rfl hL hMj

end Q484.ChartFull
