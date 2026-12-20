import Mathlib
namespace Q484.Height

/-- The scale denominator is external. The two inner degree parameters are
the exact expressions in chainWindowTower. -/
theorem chainWindowParameters (k scaleDen : ℕ) (hk : 2 ≤ k) (hden : 0 < scaleDen)
    (T₀ : ℝ) (hT : 0 ≤ T₀) :
    let p : ℕ := 2
    let v : ℕ := 154
    let d₀ := k + 157
    let b := max (v+3) (max (d₀+1) (k+66+2) + 1)
    let dBox := max (k+75) (b+6)
    let exponent := 60*k + 3904
    let C := 2*(k:ℝ) + 418 + T₀
    let z := 2*((k:ℝ)+65)
    2 ≤ p ∧ 154 ≤ v ∧ max (k+75) (v+3) ≤ d₀ ∧ 29 ≤ exponent ∧
    0 < 1/(scaleDen:ℝ) ∧ 0 ≤ T₀ ∧
    ((dBox+6:ℕ):ℝ)+1+T₀+(k:ℝ)+70+((v:ℝ)+1)+1+20 ≤ C ∧
    dBox+133 ≤ exponent ∧
    2 ≤ dBox ∧ dBox ≤ exponent+135 ∧ 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ) ∧
    2*((k:ℝ)+65) ≤ z ∧ ((dBox+10:ℕ):ℝ) ≤ 10*z ∧
    b = k+159 ∧ dBox = k+165 := by
  intro p v d₀ b dBox exponent C z
  have hb : b = k + 159 := by unfold b d₀ v; omega
  have hd : dBox = k + 165 := by unfold dBox; omega
  refine ⟨le_rfl,le_rfl,?_,?_,by positivity,hT,?_,?_,?_,?_,?_,le_rfl,?_,hb,hd⟩
  · unfold d₀ v; omega
  · unfold exponent; omega
  · rw [hd]
    unfold v C
    push_cast
    linarith
  · unfold exponent; omega
  · omega
  · unfold exponent; omega
  · unfold z exponent
    push_cast
    linarith
  · rw [hd]
    unfold z
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
#print axioms chainWindowParameters
end Q484.Height
