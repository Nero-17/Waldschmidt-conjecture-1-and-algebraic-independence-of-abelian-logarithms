import JActualMilneCanonicalCut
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

def milneInnerApproximation {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    ∃ (c : ℕ) (A₁ B₁ C₁ K₁ D : ℝ), 0 ≤ A₁ ∧ 1 ≤ B₁ ∧ 1 ≤ C₁ ∧ 0 < K₁ ∧ 0 ≤ D ∧
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop,
      ∀ (m : Fin n → ℤ) (L : ℝ), m ≠ 0 → 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
      let eta := (R j ^ b)⁻¹
      let G := Real.exp (D * L * (eta ^ c)⁻¹)
      ∃ (W V U₀ : ℝ) (a : Γ(A.variety.left,U) ⊗[K] ℂ),
        0 ≤ W ∧ W ≤ A₁ * eta⁻¹ * (2 * eta) ^ M j * G ∧
        V ≤ (Real.sqrt (K₁ * M j))⁻¹ * W ∧ U₀ ≤ B₁ * G ∧
        (∀ φ, 4 * eta ≤ ‖frame coord φ‖ →
          ‖(f m φ - chartEval φ a) * frame coord φ ^ M j‖ ≤ C₁ * (M j : ℝ) ^ g * V) ∧
        ∀ φ, ‖chartEval φ a * frame coord φ ^ M j‖ ≤ C₁ * (M j : ℝ) ^ g * (U₀ + V)

theorem milneCutoffOfInner {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)) (inner : milneInnerApproximation E emb i q) : characterCutoff84 E emb i q := by
  unfold characterCutoff84
  intro U' hU coord g hu hq hn hbase s hs n e exp he surj ker f reg growth
  obtain ⟨c,A₁,B₁,C₁,K₁,D,hA,hB,hC,hK,hD,ev⟩ :=
    inner hu hq hn hbase s hs e exp he surj ker reg growth
  refine ⟨c,A₁,B₁,C₁,K₁,D,hA,zero_le_one.trans hB,zero_le_one.trans hC,hK,?_⟩
  filter_upwards [ev] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM, hR.eventually (eventually_ge_atTop (1 : ℝ)),
    hM.eventually (eventually_ge_atTop (1 : ℝ))] with j hj hr hm
  intro m L hL hfreq eta G
  by_cases hz : m = 0
  · subst m
    have hpow : 1 ≤ R j ^ b := one_le_pow₀ hr
    have hi : 0 < eta := inv_pos.mpr (zero_lt_one.trans_le hpow)
    have hMj : 1 ≤ (M j : ℝ) := hm.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ hpow))
    have hL' := zero_le_one.trans hL
    have hg : 1 ≤ G := Real.one_le_exp_iff.mpr (by positivity)
    have hg' := zero_le_one.trans hg
    refine ⟨fun _ => 1,fun _ => 0,0,0,1,le_rfl,?_,?_,?_,?_,?_,1,?_,?_⟩
    · positivity
    · simp
    · intro φ _
      simp
    · exact one_le_mul_of_one_le_of_one_le hB hg
    · intro φ _
      rfl
    · intro φ
      change _ = 1 * character e exp 0 (E.chartLiftPoint hU hbase s hs φ) * _ - 0
      obtain ⟨w,hw⟩ := surj (E.chartLiftPoint hU hbase s hs φ)
      obtain ⟨z,hz⟩ := e.surjective w
      rw [← hw,← hz,character_exp e exp ker]
      simp [phase]
    · intro φ
      have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + ∑ i, ‖φ (coord i)‖ ^ 2) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
          (le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.univ)
            (fun i _ => sq_nonneg ‖φ (coord i)‖)) : (1 : ℝ) ≤ 1 + ∑ i, ‖φ (coord i)‖ ^ 2)
      have hf : ‖frame coord φ‖ ≤ 1 := by
        unfold frame
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ hsqrt
      simp only [map_one,one_mul,add_zero,mul_one,norm_pow]
      exact (pow_le_one₀ (norm_nonneg _) hf).trans
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hMj))
  · obtain ⟨W,Z,U₀,a,hw₀,hw,hz',hu',hin,hg⟩ := hj m L hz hL hfreq
    refine ⟨fun _ => 1,fun φ => (f m φ - chartEval φ a) * frame coord φ ^ M j,
      W,Z,U₀,hw₀,hw,hz',hin,hu',fun _ _ => rfl,a,?_,hg⟩
    intro φ
    simp only [one_mul,sub_mul,sub_sub_cancel]

end Q484.ChartFull
