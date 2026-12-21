import Q484.Spectral.StepRestriction
import Q484.Spectral.LastFactor
import Q484.Spectral.EndpointFactor
import Q484.Spectral.ContractCompose
namespace Q484.Spectral
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]

def chainLegDim29 (hs : 0 < s) (d : ℕ) (C H : Type) :
    Fin s ⊕ Bool → ExtendedSites s → Type
  | .inl j => incidenceBasis (stepSite j) (correctionTarget C H)
  | .inr false => fun _ => Unit
  | .inr true => incidenceBasis (lastPlace hs) (lastDim C H (EndIndex s d))

instance chainLegFinite29 (hs : 0 < s) (d : ℕ) (C H : Type) [Fintype C] [Fintype H] :
    ∀ j i, Fintype (chainLegDim29 hs d C H j i) := by
  rintro (j | b) i
  · unfold chainLegDim29
    infer_instance
  · cases b <;> unfold chainLegDim29 <;> infer_instance

def chainLegTensor29 (hs : 0 < s)
    (U : Fin s → Bool → Matrix H H ℂ)
    (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (L : Matrix (EndIndex s d) (C × H) ℂ) :
    ∀ j, ((i : ExtendedSites s) → chainLegDim29 hs d C H j i) → ℂ
  | .inl j => incidenceTensor (stepSite j) (correctionTarget C H) (actualStep (U j) (A j) (B j))
  | .inr false => fun _ => 1
  | .inr true => incidenceTensor (lastPlace hs) (lastDim C H (EndIndex s d))
      (contractSites (lastMaps L) lastWires)

theorem actualChainLegs29 (hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (U : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (form : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v) :
    ∀ j, ∃ X : ∀ i, Matrix (transferInput s d C H i) (chainLegDim29 hs d C H j i) ℂ,
      chainFactor M R L j = contractSites X (chainLegTensor29 hs U A B L j) := by
  rintro (j | b)
  · exact stepRestriction M R L j (U j) (A j) (B j) (form j)
  · cases b
    · exact ⟨oneSiteMaps (D := transferInput s d C H) (.inl (.inl 0)) (endpointEntry R),
        (endpointFactorRestriction M R L).symm⟩
    · exact ⟨incidenceMap (lastPlace hs) (lastDim C H (EndIndex s d))
        (incidenceRead (E := transferInput s d C H) _ _ (lastLeg hs)),
        (lastFactorRestriction hs M R L).symm⟩

#print axioms actualChainLegs29
end
end Q484.Spectral
