import Q484.HeightFull.MarkedPsiIdeal
import Q484.HeightFull.ChosenPsiJet
import Q484.HeightFull.ChosenIdealWord
namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.PositiveSection Q484.Smooth MvPolynomial
open scoped NumberField Classical
variable {F A I J T : Type} [Field F] [NumberField F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)
set_option maxHeartbeats 2000000

private theorem markedSmallIdeal (c : I → F) (L : Ideal (𝓞 F)) (hc : ∀ i, IdealClears L (c i))
    (n : ℕ) (index : Fin n → MarkParam I J) :
    gridIdealClear (L^n) (∏ i, smallCoordinate c (index i)) := by
  have hs (j : MarkParam I J) : gridIdealClear L (smallCoordinate c j) := by
    cases j with
    | inr i => exact gridIdealClear.of_scalar (hc i)
    | inl j =>
      intro m a _
      simp only [smallCoordinate,coeff_X]
      split
      · exact ⟨a,by simp⟩
      · exact ⟨0,by simp⟩
  induction n with
  | zero => rw [Fin.prod_univ_zero]; exact gridIdealClear.one _
  | succ n ih =>
    rw [Fin.prod_univ_succ,pow_succ']
    exact (hs _).mul (ih _)

theorem markedPsiCutIdeal (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (x : A → F) (k : Fin d → ℕ)
    (c : I → F) (cut J₀ D E : ℕ) (Q B H L : Ideal (𝓞 F))
    (hk : (∑ i,k i) ≤ J₀) (hd : ∀ n ≤ cut, ∀ b ∈ terms n, (q n b).totalDegree ≤ D)
    (he : ∀ i j, (W i j).totalDegree ≤ E)
    (hq : ∀ n ≤ cut, ∀ b ∈ terms n, ∀ m, IdealClears Q ((q n b).coeff m))
    (hw : ∀ i j m, IdealClears B ((W i j).coeff m))
    (hx : ∀ j, IdealClears H (x j)) (hc : ∀ i, IdealClears L (c i)) :
    gridIdealClear (Q * H^D * (B * H^E)^J₀ * factorialIdeal J₀ * L^cut)
      (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut) := by
  unfold jetCut MarkSeries.layer markedLayer
  apply gridIdealClear.sum
  intro n hn
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  apply gridIdealClear.sum
  intro b hb
  exact (markedPsiIdeal e row col W (q n b) x k J₀ D E Q B H hk (hd n h b hb) he
    (hq n h b hb) hw hx).mul ((markedSmallIdeal c L hc n (index n b)).raise h)
#print axioms markedPsiCutIdeal
end Q484.HeightGrid
