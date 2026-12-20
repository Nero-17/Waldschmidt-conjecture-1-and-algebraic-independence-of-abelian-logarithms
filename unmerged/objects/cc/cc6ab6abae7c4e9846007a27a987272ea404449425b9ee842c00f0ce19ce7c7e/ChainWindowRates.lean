import Q484.SingleCrystal.WindowLetters
namespace Q484.JointCrystal

theorem chainWindowRates (k v dPhys : ℕ) (hd : max (k+75) (v+3) ≤ dPhys)
    (T₀ : ℝ) (b₀ : ℕ) (Cmin : ℝ) (emin : ℕ) :
    let b := max (v+3) (max (dPhys+1) (k+66+2) + 1)
    let dBox := max (k+75) (b+6)
    b = dPhys+2 ∧ dBox = dPhys+8 ∧ windowPhysicalDegree dBox = dPhys ∧
    4 < dPhys ∧ k+75 ≤ dBox ∧ 2 ≤ dBox ∧
    ∃ (C z : ℝ) (exponent : ℕ), Cmin ≤ C ∧ emin ≤ exponent ∧
      ((dBox+6:ℕ):ℝ)+1+T₀+(k:ℝ)+70+((b₀:ℝ)+1)+1+20 ≤ C ∧
      dBox ≤ exponent+135 ∧ 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ) ∧
      2*((k:ℝ)+65) ≤ z ∧ ((dBox+10:ℕ):ℝ) ≤ 10*z := by
  intro b dBox
  have hb : b = dPhys+2 := by unfold b; omega
  have hbox : dBox = dPhys+8 := by unfold dBox; omega
  let z := 2*((k:ℝ)+65) + ((dBox+10:ℕ):ℝ)
  let e := max emin (max dBox ⌈3*(10*z)+4⌉₊)
  refine ⟨hb,hbox,by unfold windowPhysicalDegree; omega,by omega,by omega,by omega,
    max Cmin (((dBox+6:ℕ):ℝ)+1+T₀+(k:ℝ)+70+((b₀:ℝ)+1)+1+20),z,e,
    le_max_left _ _, le_max_left _ _, le_max_right _ _,by unfold e; omega,?_,?_,?_⟩
  · refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈3*(10*z)+4⌉₊ ≤ e+135 by unfold e; omega)
  · exact le_add_of_nonneg_right (by positivity)
  · unfold z
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) dBox]

#print axioms chainWindowRates
end Q484.JointCrystal
