import Q484.HeightFull.MarkedUnitUniform
import Q484.HeightFull.AbscissaLambda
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

theorem markedUnitUniformLambda (closed : ∀ j, Function.Surjective (q j))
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
        ∀ (y : F) (x : D → F) (T : ℝ), jointEnvelope (fun z => ∃ j, x j = z) T →
        (∀ (v : FinitePlace F) (L : Type) [NormedField L] [IsUltrametricDist L]
          [Algebra K L] (σ : F →ₐ[K] L), (∀ z : F, ‖σ z‖ = v z) →
          LocalGraph C R q s (B (w v) * r v) (lambdaFinite x v) σ.toRingHom y) →
        (∀ v : InfinitePlace F, letI := (v.embedding.comp (algebraMap K F)).toAlgebra; LocalGraph C R q s A (lambdaInfinite x v) v.embedding y) →
        jointEnvelope (fun z => y = z ∨ y⁻¹ = z)
          (H₀ + M * ((Fintype.card D : ℝ) / 2 * T)) := by
  obtain ⟨M,loss,arch,H₀,hl,hn,ha,h₀,fin,inf,glob⟩ :=
    markedUnitUniform C R q s closed B hB A
  refine ⟨M,loss,arch,H₀,hl,hn,ha,h₀,fin,inf,?_⟩
  intro F _ _ _
  obtain ⟨w,r,hr,hw,hs,h⟩ := glob F
  refine ⟨w,r,hr,hw,hs,?_⟩
  intro y x T hx
  obtain ⟨hf,hg,hcost⟩ := abscissaLambda x hx
  exact h y _ _ _ hf hg hcost

#print axioms markedUnitUniformLambda
end Q484.HeightFull
