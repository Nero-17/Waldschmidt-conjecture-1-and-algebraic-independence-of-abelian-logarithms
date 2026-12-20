import Q484.QuantFull.GraphInteger
import Q484.QuantFull.PermuteDist
import Q484.QuantFull.ThetaPhysical
import Q484.QuantFull.ThetaFour

namespace Q484.QuantTheta
open Q484.Main Q484.MovingCompare Q484.Stopping Q484.Mixed Q484.Tensor Q484.Readout
open Q484.Upper
open scoped Classical Matrix
variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] {k d m b : ℕ} {θ D η ε cutoff : ℝ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem orbitMovingClose (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (F : Set ((Fin k → Letter ι) → ℤ))
    (S : AddSubgroup ((Fin k → Letter ι) → ZMod (m^k)))
    (g : Γ → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (γ : Γ)
    (M : (Letter ι → ZMod (m^k)) ≃ₗ[ZMod (m^k)] (Letter ι → ZMod (m^k)))
    (hg : g γ = reindexUnit e M)
    (hthreshold : cutoff ≤ (b : ℝ))
    (hfreq : FrequencyBudget
      (S.map (orderedTensor (ZMod (m^k)) (Letter ι) k M).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral (m^k))) b)
    (hclose : ∀ T : AddSubgroup ((Fin k → Letter ι) → ZMod (m^k)),
      cutoff ≤ ((T ⊔ (rationalLattice (equationSpace ℚ F)).toAddSubgroup.map
        (reduceIntegral (m^k))).index : ℝ) →
      Close θ (T.map (permute (wordEquiv k e) (m^k)).toAddMonoidHom) D η ε
        (sample k τ U v ∘ wordEquiv k e))
    (hε : ε ≤ (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ ((1+θ) * exponent d k)))) :
    moving θ (S.map (permute (wordEquiv k e) (m^k)).toAddMonoidHom) g
      (periodVector τ U v ∘ e) D η γ := by
  have hi := hthreshold.trans (Nat.cast_le.mpr hfreq.1)
  rw [← rationalLattice_equations F] at hi
  obtain ⟨W,hW,hd⟩ := hclose _ hi
  refine ⟨W,?_,hd.trans hε⟩
  rw [hg,graphRelabel]
  exact hW

theorem orbitMoving (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (F : Set ((Fin k → Letter ι) → ℤ))
    (S : AddSubgroup ((Fin k → Letter ι) → ZMod (m^k)))
    (g : Γ → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (γ : Γ)
    (M : (Letter ι → ZMod (m^k)) ≃ₗ[ZMod (m^k)] (Letter ι → ZMod (m^k)))
    (hg : g γ = reindexUnit e M)
    (hthreshold : cutoff ≤ (b : ℝ))
    (hfreq : FrequencyBudget
      (S.map (orderedTensor (ZMod (m^k)) (Letter ι) k M).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral (m^k))) b)
    (hsat : ∀ T : AddSubgroup ((Fin k → Letter ι) → ZMod (m^k)),
      cutoff ≤ ((T ⊔ (rationalLattice (equationSpace ℚ F)).toAddSubgroup.map
        (reduceIntegral (m^k))).index : ℝ) →
      Q484.ThetaPlace.satisfies θ (T.map (permute (wordEquiv k e) (m^k)).toAddMonoidHom)
        D η (pull (wordEquiv k e) (equationSpace ℚ F)))
    (hdist : Metric.infDist (sample k τ U v) (equationSpace ℂ F : Set _) ≤ ε)
    (hε : Real.sqrt (Fintype.card (Fin k → Fin d) : ℝ) * ε ≤
      (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ ((1+θ) * exponent d k)))) :
    moving θ (S.map (permute (wordEquiv k e) (m^k)).toAddMonoidHom) g
      (periodVector τ U v ∘ e) D η γ := by
  refine orbitMovingClose e τ U v F S g γ M hg hthreshold hfreq ?_ hε
  intro T hi
  exact ⟨_,hsat T hi,permuteDist (wordEquiv k e) F hdist⟩

#print axioms orbitMoving
end Q484.QuantTheta
