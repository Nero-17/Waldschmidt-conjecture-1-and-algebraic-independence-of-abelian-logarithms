import Q484.ExtensionsFull.Trace
import Q484.SingleCrystal.ModelNetwork

namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout
open Q484.ExtensionsFull
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {H m N s A r ρ : ℕ} {ι V I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {B budget ε : ℝ}

set_option maxHeartbeats 3200000 in
theorem selectPairedRegister (imag : L) (himag : imag ^ 2 = -1)
    (places : Finset V) (sample : V → ι → SliceArray H m N s F)
    (hε : 0 ≤ ε)
    (model : ∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ),
      RegisterModel J I H m N s A r ρ B budget ε ((sample v i).map φ)) :
    ∃ Y : V → ι → (F →ₐ[ℚ] ℂ) →
      ((sliceWords m s × sliceEndpoint H m N s) × sliceEndpoint H m N s → ℂ),
    (∀ v i τ a b, entryRead a b (Y v i (conjEmbedding τ)) = star (entryRead a b (Y v i τ))) ∧
    (∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ),
      RegisterModel J I H m N s A r ρ B budget 0
        (fun a b => entryRead a b (Y v i (φ.restrictScalars ℚ)))) ∧
    ∀ v ∈ places, ∀ i τ, pairedProlongation L τ →
      ‖(fun ab => τ (sample v i ab.1 ab.2)) - Y v i τ‖ ≤ ε := by
  let T := V × ι × (F →ₐ[ℚ] ℂ)
  have paired (v) (hv : v ∈ places) (i) (τ : F →ₐ[ℚ] ℂ) (hτ : pairedProlongation L τ) :
      RegisterModel J I H m N s A r ρ B budget ε ((sample v i).map τ) := by
    obtain ⟨φ, rfl | rfl⟩ := hτ
    · exact model v hv i φ
    · exact registerModel_conj (model v hv i φ)
  obtain ⟨Z,hZ⟩ := select_exact (fun z : T => z.1 ∈ places ∧ pairedProlongation L z.2.2)
    (fun z => (sample z.1 z.2.1).map z.2.2) ε
    (fun z hz => paired z.1 hz.1 z.2.1 z.2.2 hz.2)
  let ii := algebraMap L F imag
  have hii : ii ^ 2 = -1 := by unfold ii; rw [← map_pow,himag,map_neg,map_one]
  let Y := fun v i => orient ii (fun σ => Z (v,i,σ))
  have hY (v) (hv : v ∈ places) (i σ) (hσ : pairedProlongation L σ) :
      RegisterModel J I H m N s A r ρ B budget 0 (Y v i σ) ∧
      ∀ a b, ‖σ (sample v i a b) - Y v i σ a b‖ ≤ ε := by
    unfold Y
    rcases orient_cases ii (fun τ => Z (v,i,τ)) σ with eq | eq
    · rw [eq]
      exact hZ (v,i,σ) ⟨hv,hσ⟩
    · rw [eq]
      obtain ⟨h₁,h₂⟩ := hZ (v,i,conjEmbedding σ) ⟨hv,pairedProlongation_conj σ hσ⟩
      refine ⟨registerModel_conj h₁,fun a b => ?_⟩
      have hh := h₂ a b
      change ‖star (σ (sample v i a b)) - Z (v,i,conjEmbedding σ) a b‖ ≤ _ at hh
      change ‖σ (sample v i a b) - star (Z (v,i,conjEmbedding σ) a b)‖ ≤ _
      rw [← norm_star, star_sub, star_star]
      exact hh
  refine ⟨fun v i σ ab => Y v i σ ab.1 ab.2, fun v i => orient_conj ii hii (fun τ => Z (v,i,τ)),
    fun v hv i φ => (hY v hv i _ (pairedProlongation_good φ)).1, ?_⟩
  intro v hv i σ hσ
  exact (pi_norm_le_iff_of_nonneg hε).mpr fun j => (hY v hv i σ hσ).2 j.1 j.2

#print axioms selectPairedRegister
end Q484.SingleCrystal
