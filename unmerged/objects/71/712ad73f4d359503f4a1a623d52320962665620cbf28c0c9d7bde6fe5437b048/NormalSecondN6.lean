import Q484.Unnumbered20.NormalRegisterTrace
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

variable {F L Core Rep : Type} [Field F] [NumberField F] [Fintype L]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}
set_option maxHeartbeats 4500000 in
theorem normal_secondN6 (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray H m N s F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * (fun j : ((Fin t → Row m s) × (Fin t → Col H m N s)) => ∏ k : Fin t, readMatrix (sample M i) (j.1 k, j.2 k)) j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hweight : R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
      (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, (fun j : ((Fin t → Row m s) × (Fin t → Col H m N s)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k)) j ≠ 0,
      discCost (shiftFraction q ((fun j : ((Fin t → Row m s) × (Fin t → Col H m N s)) => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k))) ht) ≤ P * R ^ (B - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m s) × (Fin t → Col H m N s)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (D : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), 
      RegisterModel Core Rep H m N s copies digits width entryBound budget
        ((2 : ℝ) ^ (-(P * R ^ D))) ((sample v i).map σ))
    (u a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) - rawVector ξ A‖ ≤ a₀)
    (herr : (places.card : ℝ) * ((Fintype.card L : ℝ) * discTraceError P R B C D) ≤ (2 : ℝ)^(-(u^390))) :
    ∃ Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      (∀ v ∈ places, ∀ i σ, True →
        RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ)) ∧
      TraceConclusion q t places P R B C u a₀ (fun _ _ _ => True)
        (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
        (fun v i σ ab => Y v i σ ab.1 ab.2)
        (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
          streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) := by

  let T := fun (v : Ideal (𝓞 F)) (i : L)
      (j : ((Fin t → Row m s) × (Fin t → Col H m N s))) =>
    ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k)
  refine normal_register_trace (Core := Core) (Rep := Rep)
    fw imag himag q t places hs ξ A sample T (fun _ _ _ _ _ => rfl) c res out
    P R B C hp hr (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) ?_
    hdisc M hm hx hsize D (fun v hv i σ _ => model v hv i σ) u a₀ orig ?_
  · intro v hv i
    simpa using hweight
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using herr

#print axioms normal_secondN6
end Q484.Unnumbered20
