import Q484.HeightFull.ChosenGeneratorChart
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection Filter Topology Matrix MvPolynomial
noncomputable section
open scoped Classical
variable {I J B : Type} {H : B → Type} (E : EllipticChart H)

theorem chosenValues_deriv (n : ℂ) (w u : Col I J → ℂ)
    (hs : ∀ i, E.S (w (chosenAxis i 0)) ≠ 0) (j : ChosenGenerator I J) :
    ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun a : ℂ => chosenValues E (w + a • chosenVelocity n u) j)
      (chosenGeneratorVelocity n E.g₂ u (chosenValues E (w + t • chosenVelocity n u)) j) t := by
  have h (s : Col I J) (t : ℂ) : HasDerivAt (fun a : ℂ => (w + a • chosenVelocity n u) s)
      (chosenVelocity n u s) t := by
    simpa using (((hasDerivAt_id' t).mul_const (chosenVelocity n u s)).const_add (w s))
  rcases j with _ | (⟨i,r⟩|⟨j,b⟩)
  · exact Eventually.of_forall fun t => h .scalar t
  · have hc := (E.hd.continuous.continuousAt (x := w (chosenAxis i 0)))
    have hs' : ∀ᶠ t in 𝓝 (0 : ℂ),
        E.S ((w + t • chosenVelocity n u) (chosenAxis i 0)) ≠ 0 := by
      have ht := (E.hd.continuous.continuousAt.comp (h (chosenAxis i 0) 0).continuousAt)
      exact ht.eventually_ne (by simpa using hs i)
    filter_upwards [hs'] with t ht
    have hx := (E.hX _ ht).comp t (h (chosenAxis i 0) t)
    have hy := (E.hY _ ht).comp t (h (chosenAxis i 0) t)
    have hb := (h (chosenAxis i 1) t).sub ((E.hζ _ ht).comp t (h (chosenAxis i 0) t))
    fin_cases r
    · simpa only [chosenValues,chosenGeneratorVelocity,Matrix.cons_val_zero, Function.comp_def,
        chosenVelocity_axis, neg_mul, sub_neg_eq_add] using hb
    · simpa [chosenValues,chosenGeneratorVelocity,Function.comp_def,chosenVelocity_axis] using hx
    · simpa [chosenValues,chosenGeneratorVelocity,Function.comp_def,chosenVelocity_axis] using hy
  · apply Eventually.of_forall
    intro t
    cases b
    · simpa [chosenValues,chosenGeneratorVelocity,chosenVelocity,mul_comm] using
        (h (.center j) t).neg.cexp
    · simpa [chosenValues,chosenGeneratorVelocity,chosenVelocity,mul_comm] using
        (h (.center j) t).cexp

#print axioms chosenValues_deriv
end
end Q484.HeightGrid
