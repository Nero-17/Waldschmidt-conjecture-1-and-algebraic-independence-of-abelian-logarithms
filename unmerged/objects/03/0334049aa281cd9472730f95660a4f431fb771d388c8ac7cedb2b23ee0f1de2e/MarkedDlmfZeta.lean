import Q484.HeightComplex.MarkedChartZeta
namespace Q484.HeightFull.MarkedArchClassical
open Q484.Height
noncomputable section
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency true

/-- DLMF §23.2(i): the generators are twice the oriented half-periods. -/
def dlmfPoint (a b : ℂ) (k : ℤ × ℤ) : ℂ := 2*k.1*a + 2*k.2*b

/-- DLMF (23.2.4), https://dlmf.nist.gov/23.2.E4 -/
def dlmfWp (a b z : ℂ) : ℂ :=
  1 / z^2 + ∑' k : ℤ × ℤ, if k = 0 then 0 else
    1 / (z - dlmfPoint a b k)^2 - 1 / (dlmfPoint a b k)^2

/-- DLMF (23.2.5), https://dlmf.nist.gov/23.2.E5 -/
def dlmfZeta (a b z : ℂ) : ℂ :=
  1 / z + ∑' k : ℤ × ℤ, if k = 0 then 0 else
    1 / (z - dlmfPoint a b k) + 1 / dlmfPoint a b k + z / (dlmfPoint a b k)^2

/-- DLMF (23.2.7), https://dlmf.nist.gov/23.2.E7.
The double sums converge absolutely off the lattice by the paragraph after (23.2.6). -/
def DlmfZetaPrime : Prop :=
  ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → 0 < (b/a).im →
    ∀ z : ℂ, (∀ k, z ≠ dlmfPoint a b k) →
      ∃ d : ℂ, HasDerivAt (dlmfZeta a b) d z ∧ dlmfWp a b z = -d

private theorem dlmfBasis (P : FW.Periods) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ 0 < (b/a).im ∧
    ∃ e : (ℤ × ℤ) ≃ (ℤ × ℤ), e 0 = 0 ∧ ∀ k, dlmfPoint a b k = FW.period P (e k) := by
  have ha : P.a ≠ 0 := by
    intro he
    have h := (P.independent 1 0 (by simp [he])).1
    exact one_ne_zero h
  have hb : P.b ≠ 0 := by
    intro he
    have h := (P.independent 0 1 (by simp [he])).2
    exact one_ne_zero h
  have hn : (P.b / P.a).im ≠ 0 := by
    intro h
    have he : ((P.b / P.a).re : ℂ) = P.b / P.a := by
      apply Complex.ext <;> simp [h]
    apply one_ne_zero (α := ℝ)
    apply (P.independent (-(P.b/P.a).re) 1 _).2
    rw [Complex.ofReal_neg,he,neg_mul,div_mul_cancel₀ _ ha]
    simp
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨P.a/2,-P.b/2,div_ne_zero ha two_ne_zero,div_ne_zero (neg_ne_zero.mpr hb) two_ne_zero,
      ?_,Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ),by exact Prod.ext rfl (neg_zero : -(0:ℤ) = 0),?_⟩
    · rw [show (-P.b/2)/(P.a/2) = -(P.b/P.a) by field_simp,Complex.neg_im]
      exact neg_pos.mpr h
    intro k
    simp [dlmfPoint,FW.period,Prod.map]
    ring
  · refine ⟨P.a/2,P.b/2,div_ne_zero ha two_ne_zero,div_ne_zero hb two_ne_zero,
      ?_,Equiv.refl _,rfl,?_⟩
    · rw [show (P.b/2)/(P.a/2) = P.b/P.a by field_simp]
      exact h
    intro k
    simp [dlmfPoint,FW.period,Prod.map]
    ring

theorem classicalZetaDerivative_of_dlmf (h : DlmfZetaPrime) : classicalZetaDerivative := by
  intro P z hz
  obtain ⟨a,b,ha,hb,hpos,e,hzero,he⟩ := dlmfBasis P
  have hz' (k) : e k = 0 ↔ k = 0 := by exact ⟨fun hh => e.injective (hh.trans hzero.symm),fun hh => by rw [hh,hzero]⟩
  have hζ : dlmfZeta a b = FW.zeta P := by
    funext w
    unfold dlmfZeta FW.zeta
    apply congrArg (fun v : ℂ => 1 / w + v)
    refine Eq.trans ?_ (e.tsum_eq (fun k => if k = 0 then (0 : ℂ) else
      1 / (w - FW.period P k) + 1 / FW.period P k + w / (FW.period P k)^2))
    apply tsum_congr
    intro k
    simp only [hz',he]
  have hw : dlmfWp a b z = FW.wp P z := by
    unfold dlmfWp FW.wp
    apply congrArg (fun v : ℂ => 1 / z^2 + v)
    refine Eq.trans ?_ (e.tsum_eq (fun k => if k = 0 then (0 : ℂ) else
      1 / (z - FW.period P k)^2 - 1 / (FW.period P k)^2))
    apply tsum_congr
    intro k
    simp only [hz',he]
  obtain ⟨d,hd,hv⟩ := h a b ha hb hpos z (fun k => by rw [he]; exact hz _)
  rw [← hζ,← hw,hv,neg_neg]
  exact hd
#print axioms classicalZetaDerivative_of_dlmf
end
end Q484.HeightFull.MarkedArchClassical
