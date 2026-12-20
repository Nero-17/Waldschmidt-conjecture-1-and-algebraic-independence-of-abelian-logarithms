import Q484.HeightFull.ActualPolarLawIdentify
namespace Q484.HeightFull
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1600000

/-- Distinct origin parameters and a finite negative sum already rule
out vertical secants. No additional determinant open is needed. -/
theorem actualPolarLawNotVertical {g₂ g₃ x y X Y : ℂ}
    (h : (markedShort g₂ g₃).Nonsingular x y)
    (k : (markedShort g₂ g₃).Nonsingular X Y)
    (st : -x/y ≠ -X/Y)
    (hr : markedY (-(Point.some x y h + Point.some X Y k)) / 2 ≠ 0) : x ≠ X := by
  intro hx
  subst X
  have eq := (equation_iff _ _).mp h.1
  have eq' := (equation_iff _ _).mp k.1
  simp only [markedShort] at eq eq'
  have hy : (y-Y)*(y+Y) = 0 := by linear_combination eq - eq'
  rcases mul_eq_zero.mp hy with same | opp
  · exact st (by rw [sub_eq_zero.mp same])
  · have negative : y = (markedShort g₂ g₃).negY x Y := by
      simp only [markedShort,negY]
      linear_combination opp
    rw [Point.add_of_Y_eq rfl negative,neg_zero] at hr
    exact hr (by change (0:ℂ)/2 = 0; simp)

theorem actualPolarLawDense {R I : Type} [CommRing R] [IsDomain R]
    (φ : I → R →+* ℂ) (ext : ∀ x y : R, (∀ i, φ i x = φ i y) → x = y)
    (s w t v r W l c u a b : R)
    (hw : w = l*s+c) (hv : v = l*t+c)
    (lead : IsUnit (1+a*l^2+b*l^3))
    (third : (1+a*l^2+b*l^3)*(s+t+u) + (2*a*l*c+3*b*l^2*c) = 0)
    (nw : w ≠ 0) (nv : v ≠ 0) (nW : W ≠ 0)
    (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (points : ∀ i, φ i w ≠ 0 → φ i v ≠ 0 → φ i W ≠ 0 →
      ∃ (g₂ g₃ x y X Y : ℂ) (h : (markedShort g₂ g₃).Nonsingular x y)
        (k : (markedShort g₂ g₃).Nonsingular X Y),
        let P := -(Point.some x y h + Point.some X Y k)
        φ i a = (markedShort g₂ g₃).a₄ ∧ φ i b = (markedShort g₂ g₃).a₆ ∧
        y ≠ 0 ∧ Y ≠ 0 ∧ markedY P / 2 ≠ 0 ∧
        φ i s = -x/y ∧ φ i w = -1/y ∧ φ i t = -X/Y ∧ φ i v = -1/Y ∧
        φ i r = -markedX P / (markedY P / 2)) : u = r := by
  let d := w*v*W*(s-t)*(s-r)*(t-r)
  have nd : d ≠ 0 := by
    simp only [d,mul_ne_zero_iff,sub_ne_zero]
    exact ⟨⟨⟨⟨⟨nw,nv⟩,nW⟩,st⟩,sr⟩,tr⟩
  apply mul_left_cancel₀ nd
  apply ext
  intro i
  rw [map_mul (φ i) d u,map_mul (φ i) d r]
  by_cases hi : φ i d = 0
  · rw [hi,zero_mul,zero_mul]
  apply congrArg (φ i d * ·)
  simp only [d,map_mul,map_sub,mul_ne_zero_iff,sub_ne_zero] at hi
  obtain ⟨⟨⟨⟨⟨wi,vi⟩,Wi⟩,sti⟩,sri⟩,tri⟩ := hi
  obtain ⟨g₂,g₃,x,y,X,Y,h,k,ha,hb,hy,hY,hr,hs,hwi,ht,hvi,he⟩ := points i wi vi Wi
  rw [hs,ht] at sti
  rw [hs,he] at sri
  rw [ht,he] at tri
  have hp : φ i l*x-φ i c*y = 1 := by
    rw [hw,map_add,map_mul,hs] at hwi
    field_simp at hwi
    linear_combination -hwi
  have hq : φ i l*X-φ i c*Y = 1 := by
    rw [hv,map_add,map_mul,ht] at hvi
    field_simp at hvi
    linear_combination -hvi
  have hd := (lead.map (φ i)).ne_zero
  have hu := congrArg (φ i) third
  simp only [map_add,map_mul,map_pow,map_one,map_zero,map_ofNat,ha,hb,hs,ht] at hd hu
  rw [he]
  exact actualPolarLawIdentify h k (actualPolarLawNotVertical h k sti hr)
    _ _ _ hp hq hy hY hr sti sri tri hd hu

#print axioms actualPolarLawDense
end Q484.HeightFull

