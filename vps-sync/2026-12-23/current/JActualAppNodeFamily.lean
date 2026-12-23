import JActualAppNodeSingle
import Q484.Spectral.StationFamily
namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real
open scoped Classical
set_option maxHeartbeats 1800000
theorem actualNodeFamily29 {s d t : ℕ} (U : ℝ)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f) :
    ∃ (Q : OrdinarySystem (ExtendedSites s)) (a : ℝ),
      ProbeNormal f.cost (extendedPosition s U) Q a ∧
      ∀ (K : Type) (C H : K → Type)
        [∀ k, Fintype (C k)] [∀ k, Fintype (H k)]
        [∀ k, DecidableEq (C k)] [∀ k, DecidableEq (H k)]
        (M : ∀ k, (Fin s → Fin 2) → ℕ → Matrix (C k × H k) (C k × H k) ℂ)
        (R : ∀ k, Matrix (C k × H k) (EndIndex s d) ℂ)
        (L : ∀ k, Matrix (EndIndex s d) (C k × H k) ℂ)
        (cost : K → ℕ → ℝ) (w γ : ℝ), 0 ≤ w - t*γ/2 →
        (0 < a → ∀ k, Q.value (transferInput s d (C k) (H k))
          (chainFactor (M k) (R k) (L k) (.inr true)) ≤ exp (cost k s * log 2 / a)) →
        (0 < a → ∀ k (j : Fin s), Q.value (transferInput s d (C k) (H k))
          (chainFactor (M k) (R k) (L k) (.inl j)) ≤ exp (cost k j.rev.val * log 2 / a)) →
        (∀ k, (t : ℝ)*((∑ i : Fin (s+1), cost k i.val) + γ/2) ≤ w) →
        ∀ k, f.cost (ChainSites s) (fun i => extendedPosition s U (.inl i))
          (siteBasis s d t) (chainOutput (M k) (R k) (L k)) ≤ w - t*γ/2 := by
  obtain ⟨Q,a,hn⟩ := (targetGeometry completeOrdinaryTargetsN6
    (fun _ ht => ht.1)).normal f hf (ExtendedSites s) (extendedPosition s U)
  refine ⟨Q,a,hn,?_⟩
  intro K C H _ _ _ _ M R L cost w γ hb last step saving k
  exact actualNodeSingle29 (M k) (R k) (L k) f hf (extendedPosition s U)
    Q (cost k) a w γ hn hb (fun ha => last ha k) (fun ha => step ha k) (saving k)
#print axioms actualNodeFamily29
end Q484.Spectral
