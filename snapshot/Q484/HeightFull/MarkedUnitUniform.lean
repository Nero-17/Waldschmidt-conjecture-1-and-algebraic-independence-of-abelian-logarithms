import Q484.HeightFull.MarkedUnitAssembly
import Q484.HeightFull.MarkedUnitArch
import Q484.HeightFull.MarkedUnitCost

namespace Q484.HeightFull
open NumberField Q484.Local Q484.Height.MarkedUnit Q484.AddChange
open Filter MvPolynomial Real
set_option maxHeartbeats 1200000

variable {K I D J : Type} [Field K] [NumberField K] [Fintype D] [Finite J]
  (C : MvPolynomial Unit K) (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (q : ∀ j, MvPolynomial (I ⊕ D ⊕ D) K →ₐ[K] R j)
  (s : ∀ j, (R j)ˣ)

theorem markedUnitUniform (closed : ∀ j, Function.Surjective (q j))
    (B : FinitePlace K → ℝ) (hB : ∀ᶠ v in cofinite, B v = 0) (A : ℝ) :
    ∃ (M : ℕ) (loss : FinitePlace K → ℝ) (arch H₀ : ℝ),
      (∀ᶠ v in cofinite, loss v = 0) ∧ (∀ v, 0 ≤ loss v) ∧ 0 ≤ arch ∧ 0 ≤ H₀ ∧
      (∀ (v : FinitePlace K) (r : ℝ), 0 < r →
        ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = (v z)^r) →
        ∀ (F : Type) [Field F] (σ : F →+* L) (w : F) (H : ℝ),
        LocalGraph C R q s (B v * r) H σ w →
        ‖σ w‖ ≤ exp (loss v * r + M * H) ∧ ‖σ (w⁻¹)‖ ≤ exp (loss v * r + M * H)) ∧
      (∀ [Algebra K ℂ] (F : Type) [Field F] (σ : F →+* ℂ) (w : F) (H : ℝ),
        LocalGraph C R q s A H σ w →
        ‖σ w‖ ≤ exp (arch + M * H) ∧ ‖σ (w⁻¹)‖ ≤ exp (arch + M * H)) ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (w : FinitePlace F → FinitePlace K) (r : FinitePlace F → ℝ),
        (∀ v, 0 < r v) ∧ (∀ v z, v (algebraMap K F z) = (w v z)^r v) ∧
        (∀ u, coefficientCost u (fun v => loss (w v)*r v) (fun _ => arch) ≤ H₀) ∧
        ∀ (y : F) (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ) (H : ℝ),
        (∀ v, 0 ≤ f v) → (∀ v, 0 ≤ g v) → (∀ u, coefficientCost u f g ≤ H) →
        (∀ (v : FinitePlace F) (L : Type) [NormedField L] [IsUltrametricDist L]
          [Algebra K L] (σ : F →ₐ[K] L), (∀ z : F, ‖σ z‖ = v z) →
          LocalGraph C R q s (B (w v) * r v) (f v) σ.toRingHom y) →
        (∀ v : InfinitePlace F, letI := (v.embedding.comp (algebraMap K F)).toAlgebra; LocalGraph C R q s A (g v) v.embedding y) →
        jointEnvelope (fun z => y = z ∨ y⁻¹ = z) (H₀ + M * H) := by
  obtain ⟨M,loss,arch,hl,hn,ha,fin,inf⟩ := geometric_rows C R q closed s B hB A
  obtain ⟨H₀,hH₀,hcost⟩ := markedUnitCost loss arch hn hl
  refine ⟨M,loss,arch,H₀,hl,hn,ha,hH₀,?_,?_,?_⟩
  · intro v r hr L _ _ _ hL F _ σ y H h
    exact unitPair (fin v r hr L hL F σ y H h)
  · intro _ F _ σ y H h
    exact unitPair (inf F σ y H h)
  intro F _ _ _
  obtain ⟨w,r,hr,hw,hs⟩ := hcost F
  refine ⟨w,r,hr,hw,hs,?_⟩
  intro y f g H hf hg hu hfin hinf
  refine unitEnvelope y _ f _ g H₀ M H (Nat.cast_nonneg _)
    (fun v => mul_nonneg (hn (w v)) (hr v).le) hf (fun _ => ha) hg hs hu ?_ ?_
  · intro v
    obtain ⟨L,hL,hU,hA,σ,hσ⟩ := finiteRealization K v
    have hres (z : K) : ‖algebraMap K L z‖ = (w v z)^r v := by
      rw [← σ.commutes z,hσ,hw]
    have t := fin (w v) (r v) (hr v) L hres F σ.toRingHom y (f v) (hfin v L σ hσ)
    rw [← hσ y, ← hσ (y⁻¹)]
    exact t
  · intro v
    letI := (v.embedding.comp (algebraMap K F)).toAlgebra
    exact inf F v.embedding y (g v) (hinf v)

#print axioms markedUnitUniform
end Q484.HeightFull
