import Q484.ChartFull.TubeUnion

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Charts25
open Q484.ChartFull
open Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Tubes

set_option maxHeartbeats 4000000 in
theorem chartapprox_tubes {K : Type} [Field K] [Fintype (K →+* ℂ)]
    {A : AbelianVariety K} (E : VectorExtension A) {J : Type} [Fintype J]
    {Idx : J → Type} [∀ j, Fintype (Idx j)]
    (e : ∀ j, A.variety.left ⟶ space (Idx j) K) (i : ∀ j, Idx j)
    (hi : ∀ j, (e j) ⁻¹ᵁ U K (i j) ≠ ⊥)
    {g : ℕ} (f : J → (K →+* ℂ) → (Fin (g+1) → ℝ) → ℝ)
    (b : J → (K →+* ℂ) → Fin (g+1) → ℝ)
    (realize : ∀ j, ∀ σ : K →+* ℂ, letI : Algebra K ℂ := σ.toAlgebra
      ∃ (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
        (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
        (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ]
          lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)),
        complexExponential E exp ∧ Function.Surjective exp ∧
        (∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) =
          (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) ∧
        f j σ = (fun x => projectiveNorm (projectPoint E (e j) (label exp basis comparison x)) (i j)))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ c₀ : ℝ, c ≤ c₀ →
      ∀ (σ : K →+* ℂ) (N : ℕ) (R : ℝ), 0 < N → 8 ≤ R →
      1 / (N : ℝ) ≤ (R ^ c₀)⁻¹ →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (grid : J → H ≃ (Fin (g+1) → Fin N)),
      ∃ bad : Finset H, (bad.card : ℝ) / (N : ℝ)^(g+1) ≤ C * (R ^ B)⁻¹ ∧
        ∀ x ∉ bad, ∀ j,
          (∀ k, 8 * (R ^ c₀)⁻¹ < (grid j x k).val / (N : ℝ) ∧
            (grid j x k).val / (N : ℝ) < 1 - 8 * (R ^ c₀)⁻¹) ∧
          ∀ (y : Fin (g+1) → ℝ) (t : ℝ), |a-t| ≤ (R ^ c₀)⁻¹ →
            dist (fun k => (grid j x k).val / (N : ℝ)) y ≤ (R ^ c₀)⁻¹ →
            4 * (R ^ c₀)⁻¹ < f j σ (y + t • b j σ) := by
  classical
  obtain ⟨c,C,hc,hC,h⟩ := simultaneous_tube_fraction E e i hi f b realize B hB
  refine ⟨c + 1,C,by positivity,hC,?_⟩
  intro c₀ h₀ σ N R hN hR hm a ha H _ grid
  have hr : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hw : 8 * (R ^ c₀)⁻¹ ≤ (R ^ c)⁻¹ := by
    refine le_trans ?_ (wide_width (c := c) hR)
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
    rw [← Real.rpow_neg hp.le, ← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg h₀)
  let rows := fun j => enlargedRows (grid j) (f j σ) (b j σ) a (8 * (R ^ c₀)⁻¹)
  refine ⟨Finset.univ.biUnion rows, ?_, ?_⟩
  · apply h σ N R _ hN hr hw (hm.trans (by linarith [show 0 ≤ (R ^ c₀)⁻¹ by positivity])) a ha H grid
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j,hj⟩
  · intro x hx j
    apply wide_retained (grid j) (f j σ) (b j σ) a ((R ^ c₀)⁻¹) (by positivity)
    exact fun hj => hx (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)

end Q484.Charts25
