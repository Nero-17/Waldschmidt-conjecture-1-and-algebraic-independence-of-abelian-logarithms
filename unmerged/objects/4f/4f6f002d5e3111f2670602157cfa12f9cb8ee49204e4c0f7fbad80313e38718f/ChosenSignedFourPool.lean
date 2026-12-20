import Q484.HeightFull.ChosenSignedFourRank
import Q484.HeightFull.OrbitScaledIndex

import Q484.HeightFull.MarkedTwoImages
import Q484.HeightFull.ChosenSignedFourScale
import Q484.HeightFull.ChosenSignedStage
import Q484.HeightFull.ChosenGridDirection
import Q484.HeightFull.ChosenCutBasis
import Q484.HeightFull.OrbitFourDrop
open Q484.Signed Q484.NodeVary
open Matrix Q484.Smooth Q484.Tensor Q484.CompareFull Q484.Upper Q484.Scales
open Q484.QuantTheta Q484.MovingCompare
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
theorem stage_four_signed_pool [Nonempty (MarkParam I J)]
    (r : ℕ) (hr : 0 < r) (fst snd : J → I)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) {d b : ℕ} (hb : 0 < b) (ix : Fin d ≃ Col I J)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c)
    (j seq q : ℕ → ℕ) (prime : ℕ) :
    let n := Fintype.card (MarkWord I J (2*r))
    let w := markNormalized fst snd 1 1 U v z 0 0
    let lvl := fun t => stageSize n (level b n t) (j t)
    let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError n (level b n t)) (j t)
    let pool := scaledPool b j
    Tendsto lvl atTop atTop →
    (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((lvl t)^4) : ℕ) : ℤ) ∧
      stageError n (level b n t) i ≤ ((2:ℝ)^(2*(lvl t)^5))⁻¹) →
    MarkStable fst snd 1 1 r w (cutoff b) j (level b n) →
    (∀ᶠ t in atTop, markStopped r n w (cutoff b t) (level b n t) (j t)) →
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
        (forms t) (pool t) prime (2*r) (lvl t) (q t)) →
    ∀ᶠ t in atTop,
      let N := seq t ^ (2*r)
      let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) ix
      letI : ∀ l : ↥(pool t), Fact l.val.Prime := fun l => ⟨(Finset.mem_filter.mp l.property).2⟩
      ∀ [NeZero N] (hq : q t ∣ N) (hd : ∀ l : ↥(pool t), l.val ∣ N)
        (B : ∀ l : ↥(pool t), Submodule (ZMod l.val) (MarkWord I J (2*r) → ZMod l.val)),
        (∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val (forms t)) (B l)) →
        let S := samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pool t) hq hd B
        let S' := S.map (permute idx N).toAddMonoidHom
        ∀ L : ℕ, L ≤ (seq t)^D →
        ∀ {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
          (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (_ : ∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w))
          (x : MarkParam I J → Fin L) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
        Four (relabelGroup g S') (Q484.Scales.degree b t (j t):ℝ) ((2:ℝ)^Q484.Scales.count b t (j t)) (seq t)
          (globalFullTransform (fun _ : Fin (2*r) =>
            ((markedIncrementMatrix fst snd (fullPoint a (some x)) 1 one_ne_zero Ω U hU).submatrix ix ix)ᵀ)
            (fun w => σ (eval (fun i => gridNode K (x i)) (coefficients fst snd r p a K (ix ∘ w))))) := by
  intro n w lvl forms pool growth prev stable stop sample
  unfold MarkStable at stable
  simp only [Int.cast_one] at stable
  filter_upwards [stage_four_signed_rank r hr fst snd U v z hU p a Φ ha read D hb ix c hc lvl growth,
    orbitScaledIndex ix w hb stop,prev,stable,sample,eventually_ge_atTop 1] with t run index hp hs hm ht
  intro N idx nz hq hd B h S S' L hL K _ _ σ Ω hΩ x g
  have lo : lvl t ≤ seq t := hm.1.symm ▸ hm.2.2.2.2.1
  have hi : seq t ≤ 2*lvl t := hm.1.symm ▸ hm.2.2.2.2.2.1
  have coeff := pure_stage_hb (2*r) w (cutoff b t) (stageError n (level b n t)) (j t)
    (2^prevBits b t (j t)) (one_le_pow₀ (by decide)) (fun _ h => previous_cutoff hb ht h)
  exact run _ _ _ hp hs _ lo hi L hL (forms t) rfl coeff S' (index hq hd B h).1 σ Ω hΩ x g
#print axioms stage_four_signed_pool
end Q484.HeightGrid

