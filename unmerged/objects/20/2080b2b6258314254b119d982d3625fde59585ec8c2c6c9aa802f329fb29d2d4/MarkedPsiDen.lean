import Q484.HeightFull.ChosenMarkedBounds
import Q484.HeightFull.JetDenValue
import Q484.HeightFull.ChosenIdealClear
namespace Q484.HeightGrid
open Q484.Height Q484.Signed.Direct Q484.Crystal Q484.JointCrystal Q484.Readout Q484.PositiveSection Q484.Smooth MvPolynomial
open scoped NumberField Classical
variable {F A I J : Type} [Field F] [NumberField F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)
set_option maxHeartbeats 2000000

theorem markedTransportIntegral (i j : Col I J) :
    MvPolynomial.map (algebraMap (𝓞 F) F) (chosenTransportMatrix row col (𝓞 F) i j) =
      chosenTransportMatrix row col F i j := by
  have h (a : Col I J) : MvPolynomial.map (algebraMap (𝓞 F) F)
      ((Pi.single j 1 : Col I J → MvPolynomial (MarkParam I J) (𝓞 F)) a) =
      (Pi.single j 1 : Col I J → MvPolynomial (MarkParam I J) F) a := by
    by_cases ha : a = j <;> simp [Pi.single_apply,ha]
  cases i <;> simp only [chosenTransportMatrix, Matrix.of_apply, transportedJet, Matrix.one_mulVec,
    Nat.cast_one, one_mul, map_sub, map_mul, map_add, map_neg, map_X, h]

theorem markedPsiDen (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ)
    (D : Ideal (𝓞 F))
    (hw : ∀ b : Fin (∑ i,k i) → Fin d, IdealClears D ((((∑ i,k i).factorial : F)⁻¹) *
        eval x (wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b q))) :
    gridIdealClear D (chosenMarkedJet e row col W q x k) := by
  intro m
  rw [chosenMarkedJet_expand, wordCoefficient,coeff_sum]
  apply IdealClears.sum
  intro a _
  split
  · rw [coeff_sum]
    apply IdealClears.sum
    intro b _
    let t := ∏ i, chosenTransportMatrix row col (𝓞 F) (e (b i)) (e (a i))
    have he : MvPolynomial.map (algebraMap (𝓞 F) F) t =
        ∏ i, chosenTransportMatrix row col F (e (b i)) (e (a i)) := by
      simp only [t,map_prod,markedTransportIntegral]
    rw [← he,mul_comm,coeff_C_mul,coeff_map]
    intro z hz
    obtain ⟨u,hu⟩ := hw b z hz
    exact ⟨u*t.coeff m, by rw [← mul_assoc,hu,map_mul]⟩
  · intro z _
    exact ⟨0,by simp⟩
#print axioms markedPsiDen
end Q484.HeightGrid

