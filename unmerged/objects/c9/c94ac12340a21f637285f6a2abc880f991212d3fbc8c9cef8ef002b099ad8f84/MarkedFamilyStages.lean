import Q484.SignedFull.ScaledChoice
import Q484.SignedFull.MarkedFamilySupply
import Q484.HeightGrid.StageNear
open Q484.Scales
namespace Q484.Signed
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Height Filter MvPolynomial
variable {E : Type} [Field E] [CharZero E]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

open Q484.Tensor
private theorem cm_prev {d n : ℕ} (hn4 : 4 ≤ n) (H : ℕ → ℤ)
    (hH : ∀ i < d, H i ≤ (2:ℤ)^n) (j : ℕ) (hj : j < d) :
    ∀ i < j, H i ≤ ((2^((stageSize d n j)^4) : ℕ) : ℤ) ∧
      stageError d n i ≤ ((2:ℝ)^(2*(stageSize d n j)^5))⁻¹ := by
  have hn1 : 1 ≤ n := by omega
  have hge := fun j => stageSize_ge d n j hn1
  have prev (j : ℕ) (hj : j < d) (i : ℕ) (hi : i < j) :
      H i ≤ ((2^((stageSize d n j)^4) : ℕ) : ℤ) ∧
      stageError d n i ≤ ((2:ℝ)^(2*(stageSize d n j)^5))⁻¹ := by
    have h1 := hn1.trans (hge j)
    constructor
    · refine (hH i (hi.trans hj)).trans ?_
      push_cast
      apply pow_le_pow_right₀ (by norm_num)
      exact (hge j).trans (by simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 4 by decide))
    · unfold stageError
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      have h5 : 2 ≤ (stageSize d n j)^5 := by
        exact (show 2 ≤ n by omega).trans ((hge j).trans (by
          simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 5 by decide)))
      calc
        _ ≤ (stageSize d n j)^5 * (stageSize d n j)^5 := Nat.mul_le_mul_right _ h5
        _ = (stageSize d n j)^10 := (pow_add _ 5 5).symm
        _ ≤ _ := Nat.pow_le_pow_left (stageSize_anti d n hn1 (Nat.succ_le_of_lt hi)) _
  exact prev j hj

set_option maxHeartbeats 1800000 in
theorem cm_physical_supply_of_stages {K : Type} [Field K] [CharZero K]
    (ι : E →ₐ[ℚ] K) (row col : J → I) (e n : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (x : MarkParam I J → E) (hn : n ≠ 0) (hU : U.det ≠ 0)
    (build :
  ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
    ∀ (a : MarkIndex I J → ℤ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0),
    ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
      let Φ := continuousRationalFunctional ℂ c
      ∀ read : (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f),
      let d := Fintype.card (MarkWord I J (2*r))
      let w := markNormalized row col (e:ℂ) (n:ℂ) U v z 0 0
      ∃ B : ℕ, 0 < B ∧
      ∀ j : ℕ → ℕ, (∀ᶠ l in atTop, markStopped r d w (cutoff B l) (level B d l) (j l)) →
        let W := fun l => markedStage r w (cutoff B l) (stageError d (level B d l)) (j l)
        let scale := fun l => stageSize d (level B d l) (j l)
        StoppedOrbit row col e n r w (cutoff B) j (level B d) ∧
        ∃ D : ℕ, ∀ᶠ l in atTop,
          stageCutoff r row col (e:ℂ) (n:ℂ) U v z (by exact_mod_cast hn) hU f a Φ ha read D ≤ scale l →
          (∀ i < j l, cutoff B l i ≤ ((2^((scale l)^4) : ℕ) : ℤ) ∧
            stageError d (level B d l) i ≤ ((2:ℝ)^(2*(scale l)^5))⁻¹) →
          (∀ u b, ∀ y ∈ W l, tensorAction (2*r) (markMatrix row col (e:ℂ) (n:ℂ) u b) y ∈ W l) →
          ∃ m, scale l ≤ m ∧ m ≤ 2*scale l ∧
          ∃ t b : ℕ, t*b+1 ≤ m^D ∧
          CMMatrixBatch row col r f a x U (W l) Φ (((2:ℝ)^(m^4))⁻¹) t b) :
    CMPhysicalSupply row col (ι ∘ x) := by
  refine .make ι x rfl e n U v z hn hU ?_
  intro f hf hz a ha r c Φ read d w
  obtain ⟨B,hB,work⟩ := build f hf hz a ha r c read
  refine ⟨B,hB,?_⟩
  intro j stop W scale
  obtain ⟨orbit,D,make⟩ := work j stop
  refine ⟨orbit,D,?_⟩
  filter_upwards [make,orbit.stable hn,stop,eventually_ge_atTop 1,
    (level_top B d).eventually (eventually_ge_atTop 4),
    (level_top B d).eventually (eventually_ge_atTop (stageCutoff r row col (e:ℂ) (n:ℂ) U v z
      (by exact_mod_cast hn) hU f a Φ ha read D))] with l h hs hj hh hl cut
  exact h (cut.trans (stageSize_ge d (level B d l) (j l) (by omega)))
    (cm_prev hl (cutoff B l) (fun i hi => cutoff_le hB hh hi.le) (j l) hj.1) hs

#print axioms cm_physical_supply_of_stages
end Q484.Signed
