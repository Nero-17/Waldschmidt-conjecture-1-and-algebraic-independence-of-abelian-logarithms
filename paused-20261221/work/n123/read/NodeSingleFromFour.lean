import Q484.CompareFull.LetterGrid

namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Filter Q484.Scales Q484.Perimeter Asymptotics
open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical NumberField

/-- A single eventual threshold works for the ordinary and weighted samples. -/
theorem nodeSingleFromFour {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {b : ℕ → ℝ} (hb : ∀ᶠ i in atTop, 1 ≤ b i)
    (hlog : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)))
    (E accuracy : ℝ) :
    ∀ᶠ j in atTop, ∀ {r power H n N s : ℕ} {z initial K C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k))}
      {y : (Fin k → Fin d) → ℂ} {sample : SliceArray H n N s ℂ},
      Four S (D j) (b j) (M j) y →
      ∀ target ∈ ([none, some accuracy] : List (Option ℝ)),
      PhysicalAt k d r (M j) (D j) E z initial target power K C S y sample →
      SinglePresented k d r (M j) (D j) (1/2) E z initial target power K C sample := by
  filter_upwards [fourBoth hm hd hr hl hk hdim hb hlog (max (E+3) accuracy + 2 + 1)]
    with j hfour
  intro r power H n N s z initial K C S y sample h target ht model
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · obtain ⟨W, hw, near⟩ := (hfour S y h).1
    exact model.single W hw near
  · obtain ⟨W, hw, near⟩ := (hfour S y h).2
    exact model.single W hw near

#print axioms nodeSingleFromFour
end Q484.CompareFull
