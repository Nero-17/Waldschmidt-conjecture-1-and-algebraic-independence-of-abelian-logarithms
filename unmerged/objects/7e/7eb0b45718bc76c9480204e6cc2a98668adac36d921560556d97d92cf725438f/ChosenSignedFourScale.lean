import Q484.HeightFull.ChosenSignedStage
import Q484.HeightFull.ChosenGridDirection
import Q484.HeightFull.ChosenCutBasis
import Q484.HeightFull.OrbitFourDrop
open Matrix Q484.Smooth Q484.Tensor Q484.CompareFull Q484.Upper Q484.Scales
open Q484.QuantTheta Q484.MovingCompare
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
theorem stage_four_signed_scale
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) {d b : ℕ} (hb : 0 < b) (ix : Fin d ≃ Col I J)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c) (lvl : ℕ → ℕ) (htop : Tendsto lvl atTop atTop) :
    ∀ᶠ t : ℕ in atTop, let l := lvl t
    ∀ (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ),
      (∀ i < j, H i ≤ ((2^(l^4) : ℕ) : ℤ) ∧ ε i ≤ ((2:ℝ)^(2*l^5))⁻¹) →
      let W := markedStage r (markNormalized fst snd e n U v z 0 0) H ε j
      (∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W) →
      ∀ k : ℕ, l ≤ k → k ≤ 2*l → ∀ L : ℕ, L ≤ k^D →
      ∀ (F : Set ((Fin (2*r) → Col I J) → ℤ)), W = equationSpace ℂ F →
      (∀ f ∈ F, ∀ y, (f y).natAbs ≤ 2^prevBits b t j) →
      2 ≤ Module.finrank ℚ (equationSpace ℚ F) →
      ∀ {N Δ : ℕ} (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod N)),
      (∀ (γ : CoordinateAut (Fin (2*r) → Fin d) N)
        (V : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)), Module.finrank ℚ V < Module.finrank ℚ (equationSpace ℚ F) →
        Δ ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔ (rationalLattice V).toAddSubgroup.map (reduceIntegral N)).index) →
      ∀ {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
        (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (_ : ∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w))
        (x : MarkParam I J → Fin L) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
      Four (relabelGroup g S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b t j) k
        (globalFullTransform (fun _ : Fin (2*r) =>
          ((markedIncrementMatrix fst snd (fullPoint a (some x)) n hn Ω U hU).submatrix ix ix)ᵀ)
          (fun w => σ (eval (fun i => gridNode K (x i)) (coefficients fst snd r p a K (ix ∘ w))))) := by
  let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) ix
  filter_upwards [chosenCutBasis hb c idx, htop.eventually (stage_distance_signed r fst snd e n U v z hn hU p a Φ ha read D idx c hc)] with t basis near
  intro l H ε j prev W stable k hlk hk L hL F hF coeff dim N Δ S hi K _ _ σ Ω hΩ x g
  obtain ⟨hlt,dist⟩ := near H ε j prev stable k hlk hk L hL
  change W ⊓ LinearMap.ker Φ.toLinearMap < W at hlt
  rw [hF,hc] at hlt
  obtain ⟨hdrop,q,hq,B,hB⟩ := basis j F coeff dim hlt
  refine orbitFourDrop hi _ hdrop hq B hB ?_ g
  exact dist F hF x _ (chosenGridDirection ix fst snd r p a σ U n hn Ω hU hΩ x)

#print axioms stage_four_signed_scale
end Q484.HeightGrid
