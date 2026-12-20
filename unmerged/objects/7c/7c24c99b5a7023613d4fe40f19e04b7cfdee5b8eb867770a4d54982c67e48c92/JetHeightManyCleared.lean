import Q484.CrystalFull.JetHeightManyExtension
import Q484.CrystalFull.JetHeightLogClear

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

theorem jetManyTransport_cleared_family {ι σ : Type*} [Fintype ι] [Fintype σ] (c : ι → σ)
    {F : Type*} [Field F] [NumberField F] (A B : σ → Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let N := D + H*k
      let den := r^N * (H.factorial*d^H*b)
      let cost := (H:ℝ) * Real.log ((H:ℝ)+2) + R * ((D:ℝ)+H)
      0 < den ∧ Real.log den ≤ Real.log b + cost ∧
      ∀ (K : Type*) [Field K] [CharZero K] (j : F →+* K)
        (f : MvPolynomial (ι × Fin 3) K), f.totalDegree ≤ D →
        C (b : K) * f ∈ jetIntegral _ (integralClosure ℤ K).toSubring →
        let Q := jetManyTransport c (fun s => (A s).map j) (fun s => (B s).map j) f (j u) H
        Q.totalDegree ≤ N ∧ C (den : K) * Q ∈ jetIntegral _ (integralClosure ℤ K).toSubring ∧
        ∀ φ : K →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map φ (C (den : K) * Q)))) ≤
          Real.log b + Real.log (max 1 (simplexMass (MvPolynomial.map φ f))) + 2*cost := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := jetManyTransport_extension_family c A B u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb
  obtain ⟨hp,hl,hf⟩ := h D H b hb
  refine ⟨hp,hl,?_⟩
  intro K _ _ j f hdeg hint
  obtain ⟨hN,hi,hm⟩ := hf K j f hdeg hint
  exact ⟨hN,hi,fun φ => jetHeight_log_clear φ _ hp hl (hm φ)⟩

#print axioms jetManyTransport_cleared_family
end Q484.CrystalFull
