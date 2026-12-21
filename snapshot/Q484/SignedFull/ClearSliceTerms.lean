import Q484.SignedFull.ClearSlice
import Q484.SignedFull.RightLetters

namespace Q484.HeightGrid
open Q484.Tensor MvPolynomial NumberField
noncomputable section
variable {F V X Z A I J : Type} [Field F] [NumberField F]

theorem clearsGrid.add_same {d : ℕ} {p q : MvPolynomial V F}
    (hp : clearsGrid d p) (hq : clearsGrid d q) : clearsGrid d (p + q) := by
  obtain ⟨v,hv⟩ := hp
  obtain ⟨w,hw⟩ := hq
  exact ⟨v+w, by rw [mul_add, hv, hw, map_add]⟩

theorem clearsGrid.weighted_ops {op : Z → A → Matrix X X (MvPolynomial V F)}
    {w : Z → A → F} {c : Z → Matrix X X F} {S : Finset A} {dw dop dc d : ℕ}
    (hop : ∀ t a, a ∈ S → ∀ i j, clearsGrid dop (op t a i j))
    (hw : ∀ t a, a ∈ S → ∃ z : 𝓞 F, (dw : F) * w t a = algebraMap (𝓞 F) F z)
    (hc : ∀ t i j, ∃ z : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F z)
    (hwop : dw*dop ∣ d) (hdc : dc ∣ d) (t : Z) (i j : X) :
    clearsGrid d (((∑ a ∈ S, (C (w t a) : MvPolynomial V F) • op t a) +
      (c t).map C : Matrix X X (MvPolynomial V F)) i j) := by
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply]
  refine clearsGrid.add_same (clearsGrid.sum _ _ _ ?_) ((clearsGrid.of_scalar (hc t i j)).dvd hdc)
  exact fun a ha => ((clearsGrid.of_scalar (hw t a ha)).mul (hop t a ha i j)).dvd hwop

variable [Nonempty (MarkParam I J)]

theorem MarkSeries.polyConstant_layer (x : I → F) (p : MvPolynomial (MarkParam I J) F)
    (h : ℕ) : (MarkSeries.polyConstant p).layer x h = if h = 0 then p else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [MarkSeries.layer, markedLayer, MarkSeries.polyConstant]
  · simp [MarkSeries.layer, markedLayer, MarkSeries.polyConstant, hh]

theorem MarkSeries.polyConstant_layerIntegral (x : I → F)
    {p : MvPolynomial (MarkParam I J) F} {base N factor cut deg jet u v d : ℕ}
    (hp : clearsGrid d p) (hd : d ∣ base^u*N^v)
    (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) :
    (MarkSeries.polyConstant p).layerIntegral x base N factor cut deg jet := by
  intro h _ b hb
  have hh : h = 0 := by
    by_contra hn
    simp [MarkSeries.polyConstant, hn] at hb
  subst h
  exact MarkSeries.polyConstant_integral (factor := factor) (deg := deg) (jet := jet)
    (cut := 0) x hp hd (by simpa using hu) (by simpa using hv) 0 le_rfl b hb

end
end Q484.HeightGrid
