import Q484.ChartFull.External
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.ChartFull
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4200000

theorem zeroCharacterSection {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin 0 → ℂ))
    {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)) :
    characterSection84 E emb i q := by
  unfold characterSection84
  intro V hV coord g he hq hbase s hs n e exp hexp onto ker f _ _
  have hn : n = 0 := by
    have h := (e.trans t).finrank_eq
    simpa using h
  subst n
  refine ⟨0,Eventually.of_forall ?_⟩
  intro b R M hR hM
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hR.eventually (eventually_ge_atTop 1),
    hM.eventually (eventually_ge_atTop 1)] with j hr hm
  intro m L hL _ eta H
  have he₀ : 0 ≤ eta := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hr) _)
  have hM₁ : 1 ≤ (M j : ℝ) := by
    by_contra! h
    have hz : M j = 0 := Nat.lt_one_iff.mp (by exact_mod_cast h)
    change (1:ℝ) ≤ (M j : ℝ) * (R j ^ b)⁻¹ at hm
    rw [hz,Nat.cast_zero,zero_mul] at hm
    exact (not_le.mpr zero_lt_one) hm
  have hH : 1 ≤ H := by
    unfold H
    simp only [one_mul,pow_zero,inv_one,mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM₁) (Real.one_le_exp (by linarith))
  refine ⟨1,?_,?_⟩
  · intro φ
    have hf : ‖frame coord φ‖ ≤ 1 := by
      unfold frame
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
    rw [map_one,one_mul,norm_pow]
    exact le_trans (pow_le_one₀ (norm_nonneg _) hf)
      (one_le_mul_of_one_le_of_one_le hH (le_add_of_nonneg_right (inv_nonneg.mpr he₀)))
  · intro φ _
    have hf : f m φ = 1 := by
      unfold f
      obtain ⟨z,hz⟩ := (onto.comp e.surjective) (E.chartLiftPoint hV hbase s hs φ)
      change exp (e z) = _ at hz
      rw [← hz,character_exp e exp ker]
      simp [phase]
    rw [map_one,one_mul,div_self (pow_ne_zero _ (frame_ne coord φ)),hf,sub_self,norm_zero]
    have : 0 ≤ H := zero_le_one.trans hH
    positivity

#print axioms zeroCharacterSection
end Q484.ChartFull
