import Q484.HeightFull.ChosenOrbitResidualAt
import Q484.HeightFull.ChosenOrbitSequenceAt
import Q484.HeightFull.ChosenSample
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.HeightGrid.Direct
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4000000 in
theorem chosenOrbitGridsAt [Nonempty (MarkParam I J)] (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharZero K] (x : MarkParam I J → K)
    (hΩ : Ω.adjugate.det ≠ 0)
    (run : let U := Ω.adjugate
      ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
        ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
        ∀ (r : ℕ), 0 < r → ∀ (c : (Fin (2*r) → Col I J) → ℚ),
          let Φ := continuousRationalFunctional ℂ c
          (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
          let d := Fintype.card (MarkWord I J (2*r))
          let w := twistStoppedVector row col 1 Ω B γ 0
          ∃ b₀ : ℕ, 0 < b₀ ∧
          ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
            (∀ᶠ l in atTop, ∀ i < j l,
              cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
              stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
            let scale := fun l => stageSize d (level b₀ d l) (j l)
            MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
            ∃ (seq q : ℕ → ℕ) (forms : ℕ → Set ((Fin (2*r) → Col I J) → ℤ))
              (pool : ℕ → Finset ℕ),
              (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
                ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
                  (forms l) (pool l) p (2*r) (scale l) (q l)) ∧
              ChosenOrbitSequenceAt row col r f a p x seq) :
    HasMarkedGrids Ω.adjugate (projectMarks x) := by
  let U := Ω.adjugate
  let v := fun i => (twistV Ω B i 0, twistV Ω B i 1)
  refine cm_grids_of_residuals row col 1 1 Ω.adjugate v (-γ + 0) (projectMarks x) one_ne_zero hΩ ?_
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
    have hzero : k = 0 := (algebraMap ℚ K).injective (hz.trans (map_zero _).symm)
    exact hf (const.trans (by rw [hzero,map_zero]))
  let Φ := continuousRationalFunctional ℂ c
  let dim := Fintype.card (MarkWord I J (2*r))
  let w := twistStoppedVector row col 1 Ω B γ 0
  obtain ⟨b₀,hb₀,j,growth,prev,stable,seq,q,forms,pool,sample,orbit⟩ := run f hf hz a ha r hr c read
  cases orbit with
  | @mk Δ scale k d₀ hk hd hpositive initial hinitial eF eD BF cW cM α b hα he hb cA E hbA hcE hwE
      Base _ _ place _ _ _ α₁ hα₁ L _ _ _ data =>
    have bounds : ∀ᶠ l in atTop, stageSize dim (level b₀ dim l) (j l) ≤ seq l ∧
        seq l ≤ 2*stageSize dim (level b₀ dim l) (j l) := by
      filter_upwards [sample] with l hs
      rw [hs.1]
      exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
    have recv := chosenOrbitResidualAt row col r f a scale hk hd hpositive initial hinitial eF eD BF cW cM
      hα he hb cA E hbA hcE hwE p place hα₁ (L:=L) x Ω B γ hΩ ha Φ read b₀ j data growth prev stable bounds
    unfold MarkStable at stable
    simp only [Int.cast_one] at stable
    refine ⟨(1+eD+1)+1,residual_of_gridTensor row col r Ω.adjugate f a 1 1 v (-γ + 0)
      Φ ha (1+eD+1) (cutoff b₀) (fun l => stageError dim (level b₀ dim l))
      j _ growth prev stable ?_⟩
    filter_upwards [recv,bounds,growth.eventually (eventually_ge_atTop 2)] with l hl hs hg
    obtain ⟨t,b',ht,hb',trace⟩ := hl
    refine ⟨seq l,hs.1,hs.2,t*b'+1,?_,trace hz⟩
    rw [pow_succ]
    have htwo := hg.trans hs.1
    have hp : 0 < seq l ^ (1+eD) := pow_pos (by omega) _
    have := Nat.mul_le_mul_left (seq l ^ (1+eD)) htwo
    have bound := Nat.mul_le_mul ht hb'
    rw [← pow_add] at bound
    omega
#print axioms chosenOrbitGridsAt
end Q484.Height
