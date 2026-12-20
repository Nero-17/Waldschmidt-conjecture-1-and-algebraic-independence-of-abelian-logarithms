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

def characterCutoff84 {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    ∃ (c : ℕ) (A₁ B₁ C₁ K₁ D : ℝ), 0 ≤ A₁ ∧ 0 ≤ B₁ ∧ 0 ≤ C₁ ∧ 0 < K₁ ∧
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop,
      ∀ (m : Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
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
          ∀ φ, ‖chartEval φ a * frame coord φ ^ M j‖ ≤ C₁ * (M j : ℝ) ^ g * (U₀ + V)

theorem characterSection84_of_cutoff {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (fw : characterCutoff84 E emb i q) : characterSection84 E emb i q := by
  unfold characterSection84
  intro V hV coord g he hq hbase s hs n e exp hexp onto ker f han hg
  by_cases hp : Nonempty (Γ(A.variety.left,V) →ₐ[K] ℂ)
  · obtain ⟨c,A₁,B₁,C₁,K₁,D,ha,hb,hc,hk,hj⟩ := fw he hq hp hbase s hs e exp hexp onto ker han hg
    refine ⟨c, ?_⟩
    filter_upwards [hj, eventually_ge_atTop 1] with b hbr hbpos
    intro R M hR hM
    let Y := max 1 (max D (max (C₁ * B₁) (C₁ * (Real.sqrt K₁)⁻¹ * A₁)))
    have hY : 1 ≤ Y := le_max_left _ _
    have hy : D ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
    have hl : C₁ * B₁ ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have ha' : C₁ * (Real.sqrt K₁)⁻¹ * A₁ ≤ Y :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    refine ⟨Y, lt_of_lt_of_le zero_lt_one hY, ?_⟩
    filter_upwards [hbr R M hR hM, hR.eventually (eventually_ge_atTop 2),
      hM.eventually (eventually_ge_atTop 1)] with j hj hr hprod
    intro m L hL hm eta H
    have hr' : 1 ≤ R j := by linarith
    have hrb : 2 ≤ R j ^ b := hr.trans (le_self_pow₀ hr' (by omega))
    have heta : 0 < eta := inv_pos.mpr (by linarith)
    have hsmall : 2 * eta ≤ 1 := by
      change 2 * (R j ^ b)⁻¹ ≤ 1
      rw [← div_eq_mul_inv]
      exact (div_le_one (by linarith : 0 < R j ^ b)).mpr hrb
    have hMj : 1 ≤ (M j : ℝ) := by
      exact le_trans hprod (mul_le_of_le_one_right (Nat.cast_nonneg _) (show eta ≤ 1 by linarith))
    obtain ⟨cut,v,W,vn,un,hw,hd,hs',hm',hu,hcut,halg⟩ := hj m L hL hm
    exact cutoff_uniform_bounds coord (f m) cut v (M j) g c heta hsmall hMj ha hb hc hw hk
      hL hy hl ha' hd hs' hm' hu hcut halg
  · refine ⟨0, Eventually.of_forall fun b R M _ _ => ⟨1,one_pos,?_⟩⟩
    refine Eventually.of_forall ?_
    intro j m L hL hm eta H
    exact ⟨0, fun φ => (hp ⟨φ⟩).elim, fun φ => (hp ⟨φ⟩).elim⟩
end Q484.ChartFull


