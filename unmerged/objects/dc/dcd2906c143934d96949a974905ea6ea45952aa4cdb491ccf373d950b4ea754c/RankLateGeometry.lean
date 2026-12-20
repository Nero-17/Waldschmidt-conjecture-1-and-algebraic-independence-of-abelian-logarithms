import Q484.HeightFull.RankReadResidual
import Q484.HeightFull.Rank63Joint
import Q484.HeightFull.ChosenOrbitGeometry
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
set_option maxHeartbeats 4000000 in
theorem rank63Batch.ofLateGeometry (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
    (hΩ : Ω.adjugate.det ≠ 0)
    (geometry : ∀ [Nonempty (MarkParam I J)],
      ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ r : ℕ, 0 < r → ∀ c : (Fin (2*r) → Col I J) → ℚ,
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f) →
      ∃ (B : I → Fin 2 → ℂ) (γ : J → ℂ),
      let d := Fintype.card (MarkWord I J (2*r))
      let w := twistStoppedVector row col 1 Ω B γ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∀ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop →
        (∀ᶠ l in atTop, ∀ i < j l,
          cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
          stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) →
        (∀ᶠ t in atTop, markStopped r d w (cutoff b₀ t) (level b₀ d t) (j t)) →
        let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∀ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) →
          (∀ t, NeZero (seq t ^ (2*r))) → (∀ t, q t ∣ seq t ^ (2*r)) →
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) →
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
              (forms t) (pool t) p (2*r) (stageSize d (level b₀ d t) (j t)) (q t)) →
          MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
          ChosenOrbitSequence row col r f a p x seq) :
    rank63Batch row col x := by
  refine ⟨Ω,0,0,hΩ,?_⟩
  by_cases h : Nonempty (MarkParam I J)
  · letI := h
    have levels : HasMarkedGrids Ω.adjugate (projectMarks x) := by
      let U := Ω.adjugate
      intro f hf hz a ha r c read
      have hr : 0 < r := by
        by_contra! h
        obtain rfl := Nat.eq_zero_of_le_zero h
        let k : ℚ := aeval (fun i => (a i : ℚ)) f
        have const : f = C k := by
          by_contra ne
          obtain ⟨u,hu⟩ := integralAnchor (K := ℂ) (f - C k) (sub_ne_zero.mpr ne)
          have he : markedSample 0 U (fun i => (a i : ℂ)) = markedSample 0 U (fun i => (u i : ℂ)) := by
            funext i
            simp [markedSample,pureCoordinates]
          have heq := (read (fun i => (a i : ℂ))).symm.trans
            ((congrArg (continuousRationalFunctional ℂ c) he).trans (read (fun i => (u i : ℂ))))
          simp only [pow_zero,one_mul] at heq
          have hk : algebraMap ℚ ℂ k = aeval (fun i => (a i : ℂ)) f := by
            change ((Algebra.ofId ℚ ℂ).comp (aeval (fun i => (a i : ℚ)))) f = _
            congr 1
            ext i
            simp
          apply hu
          rw [map_sub,aeval_C,hk,heq,sub_self]
        rw [const,aeval_C] at hz
        have hzero : k = 0 := (algebraMap ℚ ℚ_[p]).injective (hz.trans (map_zero _).symm)
        exact hf (const.trans (by rw [hzero,map_zero]))
      let Φ := continuousRationalFunctional ℂ c
      let dim := Fintype.card (MarkWord I J (2*r))
    
      obtain ⟨B,γ,b₀,hb,produce⟩ := geometry f hf hz a ha r hr c read
      let w := twistStoppedVector row col 1 Ω B γ 0
      let v := fun i => (twistV Ω B i 0, twistV Ω B i 1)
      have hw : w .scalar ≠ 0 := by
        simpa only [w,twistStoppedVector,markNormalized] using hΩ
      obtain ⟨j,growth,prev,stop⟩ := chosenStageStop r dim rfl w hw b₀ hb
      obtain ⟨seq,q,scale,nz,hq,hd,sample⟩ := chosenFixedSampling hr hb (Fact.out : p.Prime) w hw j stop
      obtain ⟨stable,orbit⟩ := produce j growth prev stop seq q scale nz hq hd sample
      apply rankReadResidual row col Ω.adjugate (projectMarks x) hΩ f hf hz a ha r c read v (-γ + 0)
      cases orbit with
      | @mk Δ scale k d₀ hk hd hpositive initial hinitial eF eD BF cW cM α b hα he hb cA E hbA hcE hwE
          Base _ _ place _ _ _ α₁ hα₁ L _ _ _ data =>
        have bounds : ∀ᶠ l in atTop, stageSize dim (level b₀ dim l) (j l) ≤ seq l ∧
            seq l ≤ 2*stageSize dim (level b₀ dim l) (j l) := by
          filter_upwards [sample] with l hs
          rw [hs.1]
          exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
        have recv := chosenOrbitResidual row col r f a scale hk hd hpositive initial hinitial eF eD BF cW cM
          hα he hb cA E hbA hcE hwE p place hα₁ (L:=L) x Ω B γ hΩ ha Φ read b₀ j data growth prev stable bounds
        unfold MarkStable at stable
        simp only [Int.cast_one] at stable
        refine ⟨(1+eD+1)+1,residual_of_gridTensor row col r Ω.adjugate f a 1 1 v (-γ + 0)
          Φ ha (1+eD+1) (cutoff b₀) (fun l => stageError dim (level b₀ dim l))
          j _ growth prev stable ?_⟩
        filter_upwards [recv,bounds,growth.eventually (eventually_ge_atTop 2)] with l hl hs hg
        obtain ⟨t,b',ht,hb',trace⟩ := hl
        refine ⟨seq l,hs.1,hs.2,t*b'+1,?_,receiving_batch_trace row col r f a p x Ω.adjugate _ _ _ t b' ha trace hz⟩
        rw [pow_succ]
        have htwo := hg.trans hs.1
        have hp : 0 < seq l ^ (1+eD) := pow_pos (by omega) _
        have := Nat.mul_le_mul_left (seq l ^ (1+eD)) htwo
        have bound := Nat.mul_le_mul ht hb'
        rw [← pow_add] at bound
        omega
    
    have hi := marked_independent_of_grids ℚ Ω.adjugate (projectMarks x) levels
    intro f hf hz
    exact (hf (algebraicIndependent_iff.mp hi f hz)).elim
  · exact chosenEmpty h

#print axioms rank63Batch.ofLateGeometry
end Q484.Height

