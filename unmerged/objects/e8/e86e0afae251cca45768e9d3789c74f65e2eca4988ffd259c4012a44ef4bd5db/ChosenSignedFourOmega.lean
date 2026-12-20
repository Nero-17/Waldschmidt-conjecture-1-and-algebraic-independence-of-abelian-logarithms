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
theorem stage_distance_omega (ω : ℂ)
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) {T : Type} [Fintype T] (idx : T ≃ (Fin (2*r) → Col I J))
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c) :
    ∀ᶠ l : ℕ in atTop, ∀ (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ),
      (∀ i < j, H i ≤ ((2^(l^4) : ℕ) : ℤ) ∧ ε i ≤ ((2:ℝ)^(2*l^5))⁻¹) →
      let W := markedStage r (markNormalized fst snd e n U v z 0 0) H ε j
      (∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W) →
      ∀ k : ℕ, l ≤ k → k ≤ 2*l → ∀ L : ℕ, L ≤ k^D →
      W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
      ∀ (F : Set ((Fin (2*r) → Col I J) → ℤ)), W = equationSpace ℂ F →
      ∀ i : MarkParam I J → Fin L, ∀ direction : T → ℂ,
        U.det^(2*r) • direction = gridTensor fst snd r U p a (some i) ∘ idx →
        Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • direction) : EuclideanSpace ℂ T)
          (complexSpace (pull idx (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))) : Set _) ≤
          (2:ℝ)^(-((k:ℝ)^4)) := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (Real.sqrt (Fintype.card T : ℝ) * ‖ω^(2*r) * (U.det^(2*r))⁻¹‖)
  filter_upwards [stage_near_signed r fst snd e n U v z hn hU p a Φ ha read D,
    eventually_ge_atTop (n₀+1)] with l near hl
  intro H ε j prev W stable k hlk hk L hL
  obtain ⟨hlt,y,hy,hy₀,dist⟩ := near H ε j prev stable k hlk hk L hL
  refine ⟨hlt,?_⟩
  intro F hF i direction heq
  have he : direction = ((U.det^(2*r))⁻¹ • gridTensor fst snd r U p a (some i)) ∘ idx := by
    change direction = (U.det^(2*r))⁻¹ • (gridTensor fst snd r U p a (some i) ∘ idx)
    rw [← heq,inv_smul_smul₀ (pow_ne_zero _ hU)]
  have heω : (ω^(2*r)) • direction = ((ω^(2*r) * (U.det^(2*r))⁻¹) • gridTensor fst snd r U p a (some i)) ∘ idx := by
    rw [he,mul_smul]; rfl
  rw [heω]
  refine permuteRationalDistance idx F c (by omega : 0 < k) _ ?_ ?_ ?_ (dist i)
  · exact hn₀.le.trans (by exact_mod_cast (show n₀ ≤ k by omega))
  · rw [← hF]
    exact hy i
  · rw [← hc]
    exact hy₀ i


theorem globalFullTransform_omega {k d : ℕ} (ω : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (v : (Fin k → Fin d) → ℂ) :
    globalFullTransform (fun _ : Fin k => ω • M) v =
      (ω^k) • globalFullTransform (fun _ : Fin k => M) v := by
  funext i
  simp only [Pi.smul_apply,globalFullTransform,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum,mul_assoc]
set_option maxHeartbeats 3500000 in
theorem stage_four_signed_omega (ω : ℂ) [Nonempty (MarkParam I J)]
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
            ω • ((markedIncrementMatrix fst snd (fullPoint a (some x)) 1 one_ne_zero Ω U hU).submatrix ix ix)ᵀ)
            (fun w => σ (eval (fun i => gridNode K (x i)) (coefficients fst snd r p a K (ix ∘ w))))) := by
  intro n w lvl forms pool growth prev stable stop sample
  unfold MarkStable at stable
  simp only [Int.cast_one] at stable
  letI : Nonempty I := by
    obtain ⟨(⟨i,_⟩|j)|i⟩ := ‹Nonempty (MarkParam I J)›
    · exact ⟨i⟩
    · exact ⟨fst j⟩
    · exact ⟨i⟩
  let ix₂ := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) ix
  filter_upwards [growth.eventually (stage_distance_omega ω r fst snd 1 1 U v z one_ne_zero hU p a Φ ha read D ix₂ c hc),
    chosenCutBasis hb c ix₂, growth.eventually (markedStageTwo r hr fst snd U v z hU),
    orbitScaledIndex ix w hb stop,prev,stable,sample,eventually_ge_atTop 1] with t run basis dim index hp hs hm ht
  intro N idx nz hq hd B h S S' L hL K _ _ σ Ω hΩ x g
  have lo : lvl t ≤ seq t := hm.1.symm ▸ hm.2.2.2.2.1
  have hi : seq t ≤ 2*lvl t := hm.1.symm ▸ hm.2.2.2.2.2.1
  have coeff := pure_stage_hb (2*r) w (cutoff b t) (stageError n (level b n t)) (j t)
    (2^prevBits b t (j t)) (one_le_pow₀ (by decide)) (fun _ h => previous_cutoff hb ht h)

  obtain ⟨hlt,dist⟩ := run _ _ _ hp hs _ lo hi L hL
  change equationSpace ℂ (forms t) ⊓ LinearMap.ker Φ.toLinearMap < equationSpace ℂ (forms t) at hlt
  rw [hc] at hlt
  have hd₂ := dim _ _ _ hp hs
  rw [← equation_rank_transfer] at hd₂
  change 2 ≤ Module.finrank ℂ (equationSpace ℂ (forms t)) at hd₂
  rw [equation_rank_transfer] at hd₂
  obtain ⟨hdrop,q₁,hq₁,basis₁,hb₁⟩ := basis (j t) (forms t) coeff hd₂ hlt
  rw [globalFullTransform_omega]
  refine orbitFourDrop (index hq hd B h).1 _ hdrop hq₁ basis₁ hb₁ ?_ g
  exact dist (forms t) rfl x _ (chosenGridDirection ix fst snd r p a σ U 1 one_ne_zero Ω hU hΩ x)
#print axioms stage_four_signed_omega
end Q484.HeightGrid

