import Q484.Scales.Absorption
import Q484.HeightFull.ChosenSignedFourActualScaled

open Q484.Signed Q484.NodeVary
open Matrix Q484.Smooth Q484.Tensor Q484.CompareFull Q484.Upper Q484.Scales
open Q484.QuantTheta Q484.MovingCompare
namespace Q484.HeightFull
open Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

private theorem rank61grid_bound {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ≤ (m:ℝ)^2) :
    1 ≤ m^2+1 ∧ m^2+1 ≤ m^5 ∧ x < ((m^2+1:ℕ):ℝ) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · have hp : 0 < m ^ 2 := Nat.pow_pos (by omega)
    have hmul := Nat.mul_le_mul_left (m ^ 2) hm
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 3 ≤ 5))
    rw [pow_succ m 2]
    omega
  · apply lt_of_le_of_lt hx
    push_cast
    exact lt_add_one _

set_option maxHeartbeats 3500000 in
theorem rank61AllC (ω ε₀ : ℂ) [Nonempty (MarkParam I J)]
    (r : ℕ) (hr : 0 < r) (fst snd : J → I)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (α γ : ℝ) {d b : ℕ} (hb : 0 < b) (ix : Fin d ≃ Col I J)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c)
    (j seq q : ℕ → ℕ) (prime : ℕ) (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i))) :
    let n := Fintype.card (MarkWord I J (2*r))
    let w := markNormalized fst snd ε₀ 1 U v z 0 0
    let lvl := fun t => stageSize n (level b n t) (j t)
    let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError n (level b n t)) (j t)
    let pool := scaledPool b j
    Tendsto lvl atTop atTop →
    (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((lvl t)^4) : ℕ) : ℤ) ∧
      stageError n (level b n t) i ≤ ((2:ℝ)^(2*(lvl t)^5))⁻¹) →
    RankStopStable fst snd ε₀ r w (cutoff b) j (level b n) →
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
        S'.index = seq t ∧
        1 ≤ seq t ^ 2 + 1 ∧ seq t ^ 2 + 1 ≤ seq t ^ 5 ∧ precision α (seq t) (Q484.Scales.degree b t (j t)) * smoothR (seq t)^γ < ((seq t ^ 2 + 1 : ℕ):ℝ) ∧
        ∀ {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
          (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hΩ : ∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w))
          (x : MarkParam I J → Fin (seq t ^ 2 + 1)) (n₀ : ℂ) (hn₀ : n₀ ≠ 0) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
        Four (relabelGroup g S') (Q484.Scales.degree b t (j t):ℝ) ((2:ℝ)^Q484.Scales.count b t (j t)) (seq t)
          (globalFullTransform (fun _ : Fin (2*r) =>
            ω • ((markedIncrementMatrix fst snd (fullPoint a (some x)) n₀ hn₀ Ω U hU).submatrix ix ix)ᵀ)
            (fun w => σ (eval (fun i => gridNode K (x i)) (coefficients fst snd r p a K (ix ∘ w))))) := by
  intro n w lvl forms pool growth prev stable stop sample
  have htop : Tendsto seq atTop atTop := tendsto_atTop_mono' atTop (sample.mono (fun t h =>
    show lvl t ≤ seq t from h.1.symm ▸ h.2.2.2.2.1)) growth
  filter_upwards [stage_four_signed_actual_scaled ω ε₀ r hr fst snd U v z hU p a Φ ha read 5 hb ix c hc j seq q prime
    growth prev stable stop sample, htop.eventually (eventually_ge_atTop 2), scale.precision_square α γ] with t ht hm hprec
  intro N idx nz hq hd B h S S'

  have hfour := ht hq hd B h
  have hgrid := rank61grid_bound hm hprec
  refine ⟨hfour.1, hgrid.1, hgrid.2.1, hgrid.2.2, ?_⟩
  intro K _ _ σ Ω hΩ x n₀ hn₀ g
  exact hfour.2 (seq t ^ 2 + 1) hgrid.2.1 σ Ω hΩ x n₀ hn₀ g
#print axioms rank61AllC
end Q484.HeightFull


