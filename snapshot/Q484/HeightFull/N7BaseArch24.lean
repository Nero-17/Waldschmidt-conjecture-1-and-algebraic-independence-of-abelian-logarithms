import Q484.MixedFull.MixedGridArch
namespace Q484.HeightFull
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 4000000
theorem n7BaseArch24 {dim n l : ℕ} {T ρ U F : Type} [Field F] [NumberField F] [Fintype ρ]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (A J : ℕ)
    (W : Fin l → (Unit ⊕ (Option (Fin dim) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (d b : ℕ) (H G B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hB : 0 ≤ B) {N : ℕ}
    (baseJet : U → (Fin dim → ZMod N) → (Fin dim → ℕ) → F)
    (bad' : InfinitePlace F → Finset (Fin dim → ZMod N))
    (r : InfinitePlace F → ℝ)
    (cap : ∀ v, mixedGridArchBound ρ dim l A J d b H G B ≤ r v)
    (present : ∀ (v : InfinitePlace F) i, i ∉ bad' v →
      ∃ (x : Unit ⊕ (Option (Fin dim) × ρ) → F)
        (a : Unit ⊕ (Option (Fin dim) × ρ) → (Fin l → ℕ) → F),
        (∀ t, ‖v.embedding (x t)‖ ≤ Real.exp B) ∧
        (∀ t, algebraicJet (fun j => zeroWordD W j) (aeval x) (X t) = a t) ∧
        ∀ u (k : Fin dim → ℕ), (∑ j, k j) ≤ J →
        ∃ (j : Fin l → ℕ) (m : (Fin n ⊕ T) →₀ ℕ),
          baseJet u i k = (mixedDiscJet e h (x (.inl ())) A J (letterCoeff (q u) a) j).coeff m) :
    ∀ (v : InfinitePlace F) u i, i ∉ bad' v → ∀ k, (∑ j, k j) ≤ J →
      ‖v.embedding (baseJet u i k)‖ ≤ r v := by
  intro v u i hi k hk
  obtain ⟨x,a,hx,ha,read⟩ := present v i hi
  obtain ⟨j,m,eq⟩ := read u k hk
  rw [eq]
  exact (mixedDiscArch e h q A J W d b H G B hd he hc hw hpA hwA hG hB
    v.embedding x hx a ha u j m).trans (cap v)
#print axioms n7BaseArch24
end Q484.HeightFull