import Q484.HeightSilvermanGeometric

namespace Q484.HeightExtension
open Q484.AddChange

variable {F K L I : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field L] [NumberField L] [Fintype I]

theorem projectiveHeight_embedding (σ : F →+* K) (x : I → F) (b : I)
    (hb : x b ≠ 0) (c : K) (hc : c ≠ 0) :
    Height.logHeight (c • (fun i => σ (x i))) / Module.finrank ℚ K =
      Height.logHeight x / Module.finrank ℚ F := by
  letI : Algebra F K := σ.toAlgebra
  have h := abscissaBaseChange (K := K) ((x b)⁻¹ • x)
  have h₁ : ((x b)⁻¹ • x) b = 1 := inv_mul_cancel₀ hb
  have h₂ : (fun i => algebraMap F K (((x b)⁻¹ • x) i)) b = 1 := by
    exact (congrArg (algebraMap F K) h₁).trans (map_one _)
  rw [affineHeight_eq_of_one_coord _ b h₂, affineHeight_eq_of_one_coord _ b h₁] at h
  have he : (fun i => algebraMap F K (((x b)⁻¹ • x) i)) =
      σ ((x b)⁻¹) • (fun i => σ (x i)) := by
    funext i
    exact map_mul σ _ _
  rw [he, Height.logHeight_smul_eq_logHeight _
    ((map_eq_zero_iff σ σ.injective).not.mpr (inv_ne_zero hb)),
    Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hb)] at h
  rw [Height.logHeight_smul_eq_logHeight _ hc]
  exact h

theorem projectiveHeight_tower (σ : F →+* K) (τ : K →+* L)
    (x : I → F) (b : I) (hb : x b ≠ 0) (c : K) (hc : c ≠ 0)
    (d : L) (hd : d ≠ 0) :
    Height.logHeight (d • (fun i => τ (c * σ (x i)))) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ F := by
  exact (projectiveHeight_embedding τ (c • (fun i => σ (x i))) b
    (mul_ne_zero hc ((map_eq_zero_iff σ σ.injective).not.mpr hb)) d hd).trans
      (projectiveHeight_embedding σ x b hb c hc)

end Q484.HeightExtension

