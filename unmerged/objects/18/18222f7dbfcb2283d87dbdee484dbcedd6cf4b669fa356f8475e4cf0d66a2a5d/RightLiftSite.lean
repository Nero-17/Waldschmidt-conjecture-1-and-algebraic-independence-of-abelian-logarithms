import Q484.SignedFull.RightCorrectedSite
import Q484.SignedFull.RightFullReceive
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {I J V X F W Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    {m s : ℕ} {Ξ : Type}

theorem right_lift_site {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (op : Ξ → Matrix X X (MvPolynomial V F))
    (L : Ξ → Matrix X X F) (Dstar : Ξ → Matrix X X K)
    (corr : Matrix X X F) (lift : Ξ → Matrix X X F)
    {B δ ε : ℝ} (hδ : δ ≤ B) (hε : ε ≤ B) (hL : ∀ z i j, ‖σ (L z i j)‖ ≤ B) :
    let D := fun z => (op z).map (fun p => eval x (MvPolynomial.map σ (chartSubstitution row col scale idx p)))
    let E := fun z => (L z).map σ - Dstar z + D z * (1 - corr.map σ)
    (∀ z i j, ‖Dstar z i j - D z i j‖ ≤ δ) →
    (∀ z i j, ‖E z i j - σ (lift z i j)‖ ≤ ε) →
    ∀ z i j,
    let raw := op z * corr.map (C : F →+* MvPolynomial V F) + (lift z).map C
    localPair B (max δ ε) (σ (L z i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale idx (raw i j)))) := by
  intro D E hD hE z i j raw
  have hC (a : F) : algebraMap F (MvPolynomial (MarkParam I J) F) a = C a := rfl
  have hev : eval x (MvPolynomial.map σ (chartSubstitution row col scale idx (raw i j))) =
      (D z * corr.map σ + (lift z).map σ) i j := by
    simp only [D,raw,Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,chartSubstitution,
      map_add,map_sum,map_mul,aeval_C,hC,MvPolynomial.map_C,eval_C]
  rw [hev]
  have hid : σ (L z i j) - (D z * corr.map σ + (lift z).map σ) i j =
      (Dstar z i j - D z i j) + (E z i j - σ (lift z i j)) := by
    simp only [E, Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply]
    abel
  have hdiff := (ultra _ _).trans (max_le_max (hD z i j) (hE z i j))
  rw [← hid] at hdiff
  refine ⟨hL z i j, ?_, hdiff⟩
  have hu := ultra (σ (L z i j)) (-(σ (L z i j) - (D z * corr.map σ + (lift z).map σ) i j))
  rw [norm_neg, show σ (L z i j) + -(σ (L z i j) - (D z * corr.map σ + (lift z).map σ) i j) =
    (D z * corr.map σ + (lift z).map σ) i j by abel] at hu
  exact hu.trans (max_le (hL z i j) (hdiff.trans (max_le hδ hε)))

#print axioms right_lift_site
end Q484.HeightGrid

