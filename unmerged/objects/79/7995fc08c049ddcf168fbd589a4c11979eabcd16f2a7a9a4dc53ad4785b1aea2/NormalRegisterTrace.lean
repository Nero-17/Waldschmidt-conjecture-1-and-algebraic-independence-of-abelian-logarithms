import Q484.Unnumbered20.NormalPackedObstruction
import Q484.ExtensionsFull.Trace
import Q484.TraceFull.Fit
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

variable {F L Core Rep : Type} [Field F] [NumberField F] [Fintype L]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}
set_option maxHeartbeats 4500000 in
theorem normal_register_trace (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray H m N s F)
    (T : Ideal (𝓞 F) → L → ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (hT : ∀ v ∈ places, ∀ i r c, T v i (r,c) =
      ∏ k : Fin t, readMatrix (sample v i) (r k,c k))
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, T v i j ≠ 0,
      discCost (shiftFraction q (T v i) ht) ≤ P * R ^ (B - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m s) × (Fin t → Col H m N s)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (D : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), good v i σ →
      RegisterModel Core Rep H m N s copies digits width entryBound budget
        ((2 : ℝ) ^ (-(P * R ^ D))) ((sample v i).map σ))
    (u a₀ : ℝ)
    (orig : ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) - rawVector ξ A‖ ≤ a₀)
    (herr : (∑ _v ∈ places, ∑ _i : L, discTraceError P R B C D) ≤ (2 : ℝ)^(-(u^390))) :
    ∃ Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ)) ∧
      TraceConclusion q t places P R B C u a₀ good
        (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
        (fun v i σ ab => Y v i σ ab.1 ab.2)
        (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
          streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) := by
  obtain ⟨Y,hy,hmodel,lift,hG,he,hl⟩ :=
    register_trace fw imag himag q t places hs ξ A sample T hT c res out
      P R B C hp hr good hconj hweight hdisc M hm hx hsize D model
  refine ⟨Y,hy,hmodel,lift,fun j => (Algebra.trace ℚ F
    (rawTraceArray places (fun _ => Finset.univ) ξ A lift T j) : ℝ),hl,hG,?_⟩
  intro rounded
  let value := fun v i => ∑ σ ∈ Finset.univ.filter (good v i),
    σ (lift v i) • sampleTensorFrob (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
      t (fun ab => Y v i σ ab.1 ab.2)
  exact rawApprox places (fun _ => Finset.univ) ξ A lift T _ rounded value
    (fun _ _ => discTraceError P R B C D) orig (fun v hv i _ => he v hv i)
    le_rfl (add_le_add (add_le_add le_rfl herr) le_rfl)

#print axioms normal_register_trace
end Q484.Unnumbered20
