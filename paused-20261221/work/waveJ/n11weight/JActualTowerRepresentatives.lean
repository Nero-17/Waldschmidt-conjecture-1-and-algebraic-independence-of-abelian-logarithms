import N11OrbitExact
namespace Q484.OnePlaceFull
open Q484.Criterion Module
open scoped Classical

theorem actualTowerRepresentatives {B F I : Type} [Field B] [NumberField B]
    [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F] [Algebra B ℂ]
    (b : B) (hb : star (algebraMap B ℂ b) ≠ algebraMap B ℂ b)
    (P : I → (F →ₐ[ℚ] ℂ) → Prop)
    (node : ∀ i (φ : F →ₐ[B] ℂ), P i (φ.restrictScalars ℚ)) :
    ∃ R : Finset (F →ₐ[ℚ] ℂ), R ⊆ fixedSet B F ∧
      (∀ σ ∈ R, conjEmbedding σ ∉ R) ∧ fixedSet B F ⊆ paired R ∧
      (2 * (R.card : ℝ)) / (finrank ℚ F : ℝ) = 2 / (finrank ℚ B : ℝ) ∧
      ∀ i σ, σ ∈ R → P i σ := by
  have hall : ∀ σ ∈ fixedSet B F, conjEmbedding σ ≠ σ := by
    intro σ hs
    unfold fixedSet at hs
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hs
    intro he
    have h := DFunLike.congr_fun he (algebraMap B F b)
    change star (φ (algebraMap B F b)) = φ (algebraMap B F b) at h
    rw [φ.commutes] at h
    exact hb h
  obtain ⟨R, sub, sep, cover, weight⟩ := n11OrbitExact B F hall
  have hn : ¬ ∀ z : B, star (algebraMap B ℂ z) = algebraMap B ℂ z := fun h => hb (h b)
  rw [if_neg hn] at weight
  refine ⟨R, sub, sep, cover, weight, ?_⟩
  intro i σ hσ
  have hs := sub hσ
  unfold fixedSet at hs
  obtain ⟨φ, _, he⟩ := Finset.mem_image.mp hs
  exact Eq.mp (congrArg (P i) he) (node i φ)

#print axioms actualTowerRepresentatives
end Q484.OnePlaceFull
