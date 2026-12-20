import Q484.HeightFull.FrequencyStage
import Q484.HeightFull.StoppedGrids
import Q484.HeightFull.StoppedUpper
import Q484.HeightFull.ReceivingBatch
import Q484.SignedFull.FamilyStopped

namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def ChosenBatches (row col : J → I) (e n : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p]) : Prop :=
  ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
    ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
    ∀ (r : ℕ), 0 < r → ∀ (c : (Fin (2*r) → Col I J) → ℚ),
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := markNormalized row col (e:ℂ) (n:ℂ) U v z 0 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
      ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
        (∀ᶠ l in atTop, ∀ i < j l,
          cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
          stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
        let W := fun l => markedStage r w (cutoff b₀ l) (stageError d (level b₀ d l)) (j l)
        let scale := fun l => stageSize d (level b₀ d l) (j l)
        MarkStable row col e n r w (cutoff b₀) j (level b₀ d) ∧
        ∃ D : ℕ, ∀ᶠ l in atTop, ∃ m, scale l ≤ m ∧ m ≤ 2*scale l ∧
          ∃ t b : ℕ, t*b+1 ≤ m^D ∧
          ReceivingBatch row col r f a p x U (W l) Φ (((2:ℝ)^(m^4))⁻¹) t b

set_option maxHeartbeats 1800000 in
theorem ChosenBatches.grids {row col : J → I} {e n : ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {v : I → ℂ × ℂ} {z : J → ℂ}
    {p : ℕ} [Fact p.Prime] {x : MarkParam I J → ℚ_[p]}
    (batch : ChosenBatches row col e n U v z p x) (hn : n ≠ 0) (hU : U.det ≠ 0) :
    HasMarkedGrids U (projectMarks x) := by
  refine cm_grids_of_residuals row col (e:ℂ) (n:ℂ) U v z _ (by exact_mod_cast hn) hU ?_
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
  obtain ⟨b,hb,j,growth,prev,stable,D,jets⟩ := batch f hf hz a ha r hr c read
  let d := Fintype.card (MarkWord I J (2*r))
  refine ⟨D+1,residual_of_gridTensor row col r U f a (e:ℂ) (n:ℂ) v z
    (continuousRationalFunctional ℂ c) ha D (cutoff b) (fun l => stageError d (level b d l))
    j _ growth prev stable ?_⟩
  filter_upwards [jets] with l hl
  obtain ⟨m,lower,upper,t,b,degree,data⟩ := hl
  exact ⟨m,lower,upper,t*b+1,degree,
    receiving_batch_trace row col r f a p x U _ _ _ t b ha data hz⟩

#print axioms ChosenBatches.grids
end Q484.Height
