import Q484.HeightFull.MarkedRatioRows

namespace Q484.HeightFull
open Q484.Height.MarkedProjection
open scoped Classical
variable {F I : Type} [Field F] {K : I → Type}

theorem markedRatioPlace {ok : Prop} (a : Values (F:=F) K)
    (v : F → ℝ) (hv₀ : v 0 = 0) (hv₁ : v 1 = 1) (H : ℝ) (hH : 0 ≤ H)
    (hx : ok → v a.X ≤ Real.exp H)
    (hb : ok → ∀ i, v (a.B i) ≤ Real.exp H)
    (hw : ok → ∀ i, v (a.W i) ≤ Real.exp H)
    (hw' : ok → ∀ i, v (a.W' i) ≤ Real.exp H)
    (hu : ok → ∀ i j, v ((a.W i - a.U i j)⁻¹) ≤ Real.exp H)
    (hy : ok → ∀ i j, v (a.Y i j) ≤ Real.exp H)
    (hy' : ok → ∀ i j, v ((a.Y i j)⁻¹) ≤ Real.exp H) :
    ∀ j : Unit × P K, v (point ok a j.1 j.2 / point ok a j.1 (denom K j.1)) ≤ Real.exp H := by
  rintro ⟨_,j⟩
  by_cases h : ok
  · cases j with
    | none => simpa [point,denom,h,hv₁] using Real.one_le_exp_iff.mpr hH
    | some i =>
      simp only [point,denom,if_pos h,div_one]
      rcases i with _|⟨i,l⟩|⟨⟨i,j⟩,l⟩
      · exact hx h
      · fin_cases l
        · exact hb h i
        · exact hw h i
        · exact hw' h i
      · fin_cases l
        · exact hu h i j
        · exact hy h i j
        · exact hy' h i j
  · simpa [denom,point,h,hv₀] using (Real.exp_pos H).le

#print axioms markedRatioPlace
end Q484.HeightFull
