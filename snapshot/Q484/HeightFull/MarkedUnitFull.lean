import Q484.HeightFull.MarkedUnitUniform
import Q484.HeightFull.MarkedUnitAtlas

namespace Q484.HeightFull
open NumberField Q484.Local Q484.Height.MarkedUnit Q484.AddChange
open Filter MvPolynomial Real
set_option maxHeartbeats 1200000

variable {K I D J : Type} [Field K] [NumberField K] [Fintype D] [Finite J]
  (C : MvPolynomial Unit K) (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (q : ∀ j, MvPolynomial (I ⊕ D ⊕ D) K →ₐ[K] R j)
  (s : ∀ j, (R j)ˣ)

theorem markedUnitAtlas (closed : ∀ j, Function.Surjective (q j))
    {T : Type} [Finite T] (P : T → MvPolynomial (Fin 3 × I) K) (b : J → Kˣ) :
    ∃ (M : ℕ) (loss : FinitePlace K → ℝ) (arch H₀ : ℝ),
      (∀ᶠ v in cofinite, loss v = 0) ∧ (∀ v, 0 ≤ loss v) ∧ 0 ≤ arch ∧ 0 ≤ H₀ ∧
      (∀ (v : FinitePlace K) (r : ℝ), 0 < r →
        ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = (v z)^r) →
        ∀ (F : Type) [Field F] (σ : F →+* L) (w : F) (H : ℝ),
        AtlasGraph C R q s P b H σ w →
        ‖σ w‖ ≤ exp (loss v * r + M * H) ∧ ‖σ (w⁻¹)‖ ≤ exp (loss v * r + M * H)) ∧
      (∀ [Algebra K ℂ] (F : Type) [Field F] (σ : F →+* ℂ) (w : F) (H : ℝ),
        AtlasGraph C R q s P b H σ w →
        ‖σ w‖ ≤ exp (arch + M * H) ∧ ‖σ (w⁻¹)‖ ≤ exp (arch + M * H)) ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (w : FinitePlace F → FinitePlace K) (r : FinitePlace F → ℝ),
        (∀ v, 0 < r v) ∧ (∀ v z, v (algebraMap K F z) = (w v z)^r v) ∧
        (∀ u, coefficientCost u (fun v => loss (w v)*r v) (fun _ => arch) ≤ H₀) ∧
        ∀ (y : F) (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ) (H : ℝ),
        (∀ v, 0 ≤ f v) → (∀ v, 0 ≤ g v) → (∀ u, coefficientCost u f g ≤ H) →
        (∀ (v : FinitePlace F) (L : Type) [NormedField L] [IsUltrametricDist L]
          [Algebra K L] (σ : F →ₐ[K] L), (∀ z : F, ‖σ z‖ = v z) →
          AtlasGraph C R q s P b (f v) σ.toRingHom y) →
        (∀ v : InfinitePlace F, letI := (v.embedding.comp (algebraMap K F)).toAlgebra; AtlasGraph C R q s P b (g v) v.embedding y) →
        jointEnvelope (fun z => y = z ∨ y⁻¹ = z) (H₀ + M * H) := by
  obtain ⟨A,B,_,_,hB,harch,hfinite⟩ := selected_uniform P b
  obtain ⟨M,loss,arch,H₀,hl,hn,ha,hH₀,fin,inf,hcost⟩ :=
    markedUnitUniform C R q s closed B hB A
  refine ⟨M,loss,arch,H₀,hl,hn,ha,hH₀,?_,?_,?_⟩
  · intro v r hr L _ _ _ hL F _ σ y H h
    exact fin v r hr L hL F σ y H (h _ (hfinite v r hr L hL))
  · intro _ F _ σ y H h
    exact inf F σ y H (h _ harch)
  intro F _ _ _
  obtain ⟨w,r,hr,hw,hs,rows⟩ := hcost F
  refine ⟨w,r,hr,hw,hs,?_⟩
  intro y f g H hf hg hu hfin hinf
  refine rows y f g H hf hg hu ?_ ?_
  · intro v L _ _ _ σ hσ
    have hres (z : K) : ‖algebraMap K L z‖ = (w v z)^r v := by
      rw [← σ.commutes z,hσ,hw]
    exact hfin v L σ hσ _ (hfinite (w v) (r v) (hr v) L hres)
  · intro v
    letI := (v.embedding.comp (algebraMap K F)).toAlgebra
    exact hinf v _ harch

#print axioms markedUnitAtlas
end Q484.HeightFull
