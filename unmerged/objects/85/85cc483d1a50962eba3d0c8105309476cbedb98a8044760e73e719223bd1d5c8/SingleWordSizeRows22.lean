import Q484.CompareFull.ExpandAlphabet
import Q484.SignedFull.DirectMeasuredBudget
import Q484.SignedFull.DirectIdealUnion
namespace Q484.CompareFull
open Q484.Smooth Q484.MovingCompare Q484.HeightGrid.Direct Q484.Local NumberField
open scoped Classical NumberField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {k d m slots J : ℕ} {β I G K : Type} [Field K] [NumberField K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))


theorem single_word_size_rows22
    (raw : R × BoundedFrequency d m → Matrix F F K) (U : Matrix F F K)
    (right : UnitSign → Matrix Rows Rows K)
    {costL costR archL archR W : ℝ} {u len n l : ℕ}
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (hall : ∀ (σ : K →+* ℂ) a i j, ‖σ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL)
    {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) (hlog : normalizedLogNorm D ≤ costR)
    (hden : ∀ a i j, IdealClears D (right a i j))
    (harch : ∀ (σ : K →+* ℂ) a i j, ‖σ (right a i j)‖ ≤ (2:ℝ)^archR)
    (hd : Fintype.card Rows ≤ 2^(u/2))
    (hcost : (len:ℝ)*(costL+costR) ≤ W*Real.log 2)
    (hw : (len:ℝ)*((u:ℝ)+max (max archL archR) 0+1) ≤ W)
    (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (SingleAlphabet R d m))
    (hlen : ∀ a j, (digits a j).length ≤ len) :
    Nonempty (WordSize (n:=n) (l:=l) x
      (singleLetters T Y (fun r a => raw (r,a) * U) right) digits W ((2:ℝ)^W)) := by
  obtain ⟨E,hE,hlogE,clear⟩ := jointEnvelope.ideal env
  have hnorm : normalizedLogNorm (E*D) ≤ costL+costR := by
    have h := directIdealUnionCost hE hD
    rw [← add_div] at h
    exact (le_of_eq ((div_left_inj' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp h)).trans
      (add_le_add hlogE hlog)
  have hz : IdealClears (E*D) (0:K) := fun _ _ => ⟨0,by simp⟩
  refine ⟨⟨E*D,mul_ne_zero hE hD,len,(2:ℝ)^(max (max archL archR) 0),by positivity,
    fun a j _ => hlen a j,?_,?_,measured_word_budget hd (le_max_right _ _) hw,
    (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)).trans hcost⟩⟩
  · intro _ _ _ s _ i j
    cases s with
    | inl z =>
      simp only [singleLetters,Sum.elim_inl,fieldOriginalShift,Matrix.of_apply]
      split_ifs <;> first | exact hz | exact (clear _ ⟨(z.1,z.2),_,_,rfl⟩).restrict Ideal.mul_le_left
    | inr a => exact (hden a i j).restrict Ideal.mul_le_right
  · intro _ _ _ s _ σ i j
    cases s with
    | inl z =>
      simp only [singleLetters,Sum.elim_inl,fieldOriginalShift,Matrix.of_apply]
      split_ifs
      · exact (hall σ (z.1,z.2) _ _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          ((le_max_left _ _).trans (le_max_left _ _)))
      all_goals rw [map_zero,norm_zero]; positivity
    | inr a => exact (harch σ a i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((le_max_right _ _).trans (le_max_left _ _)))

#print axioms single_word_size_rows22
end
end Q484.CompareFull

