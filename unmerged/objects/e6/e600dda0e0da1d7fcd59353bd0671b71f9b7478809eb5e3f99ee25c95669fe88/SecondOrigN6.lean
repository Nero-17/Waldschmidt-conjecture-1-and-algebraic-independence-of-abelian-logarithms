import Q484.Unnumbered20.NormalSecondN6
import Q484.TraceFull.Original
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

variable {F L Core Rep : Type} [Field F] [NumberField F] [Fintype L]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}
set_option maxHeartbeats 4500000 in
theorem second_origN6 (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (A : ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray H m N s F)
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
    (e : Ideal (𝓞 F) → ℕ) (hn : ∀ v ∈ places, v ≠ ⊥)
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (b : ↥places → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val)
    (hP : ∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ (P / 3))
    (original : Matrix (Row m s) (Col H m N s) F)
    (hA : ∀ j, A j = ∏ k, original (j.1 k) (j.2 k)) (H₀ : ℝ)
    (env : Q484.Local.jointEnvelope (fun z => ∃ i j, original i j = z) H₀)
    (cost : discCost (enlargedIdeal q places e) + t * (H₀ / Real.log 2) ≤ -(q : ℝ))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (B₀ δ : ℝ)
    (realErr : ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) -
      traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ B₀)
    (charge : δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * B₀ ≤ a₀)
    (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (inside : ∀ v, ∀ x : F, ‖embed v x‖ ≤ 1 → x ∈ nodeRing F v.val)
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (fit : ∀ v j, ‖embed v (A j) - ∑ i, coeff v i * embed v
      (∏ k : Fin t, readMatrix (sample v.val i) (j.1 k, j.2 k))‖ ≤ (2 : ℝ) ^ (-P))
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


  obtain ⟨ξ,hξ,out,orig⟩ := original_select fw q t places e hs hn K embed hint hunit
    b hb P hP original A hA env cost σ₀ hne
    (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) realErr size
  obtain ⟨c,res⟩ := all_fit_residual places (nodeRing F) K embed hdense ultra inside A
    (fun v i j => ∏ k : Fin t, readMatrix (sample v i) (j.1 k, j.2 k))
    q ξ P hq hξ htwo coeff fit
  exact normal_secondN6 (Core := Core) (Rep := Rep) fw imag himag q t places hs ξ A
    sample c res out P R B C hp hr hweight hdisc M hm hx hsize D model u a₀
    (orig.trans charge) herr

#print axioms second_origN6
end Q484.Unnumbered20
