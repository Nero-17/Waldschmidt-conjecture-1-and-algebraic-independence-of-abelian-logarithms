import JActualFourth1721
namespace Q484.Native1421

theorem fifth17PeriodProduct {ι R S Node Emb Base : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (τ : R) (res : Emb → Base) (M : Node → Emb → Matrix ι ι R)
    (D Ω : Base → Matrix ι ι R) (K : Node → Matrix ι ι R)
    (hτ : IsUnit τ) (hM : ∀ a ρ, K a * M a ρ = Ω (res ρ))
    (hD : ∀ b, D b * Ω b = τ • (1 : Matrix ι ι R))
    (σ : R →+* S) :
    ∀ a ρ, σ τ • ((M a ρ).map σ)⁻¹ = (D (res ρ)).map σ * (K a).map σ := by
  refine third17IncrementAcrossEmbeddings τ M (D ∘ res) K hτ ?_ σ
  intro a ρ
  rw [mul_assoc, hM, Function.comp_apply, hD]

theorem fifth21RootTranscendental {F K T I : Type*} [Field F] [Field K] [Field T]
    [Algebra F T] [Algebra K T] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (v : I → K) (r : Bool → K)
    (ht : Transcendental F (algebraMap K T (r false / r true)))
    (h : ∀ c : K, (M + c • Matrix.vecMulVec v v).det = r false - c * r true) :
    (∃! c : K, (M + c • Matrix.vecMulVec v v).det = 0) ∧
      ∀ c : K, (M + c • Matrix.vecMulVec v v).det = 0 →
        Transcendental F (algebraMap K T c) := by
  have hne : r true ≠ 0 := by
    intro hz
    apply ht
    rw [hz, div_zero, map_zero]
    exact isAlgebraic_zero
  obtain ⟨_,_,root,unique⟩ := fourth21Root M v r h hne
  refine ⟨unique, ?_⟩
  intro c hc
  rw [(root c).mp hc]
  exact ht
end Q484.Native1421
