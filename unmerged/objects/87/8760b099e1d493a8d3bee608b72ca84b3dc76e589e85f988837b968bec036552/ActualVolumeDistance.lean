import Q484.CompareFull.Four
import Q484.TraceNext.PaperSlack

namespace Q484.TraceNext
open Q484.MovingCompare Q484.Scales Q484.CompareFull Q484.Tensor Q484.General Filter Asymptotics

theorem actualVolumeExponents (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let c := ((2*(k+65):ℕ):ℝ)
    let z := 10*c+C
    let E := 6*z+1
    0 < c ∧ 41 ≤ z ∧ 10*c ≤ z ∧ C ≤ z ∧ 2*(2*(z+1)+1) ≤ E ∧
      3*(2*z)+1 ≤ E := by
  intro c z E
  have hc : 130 ≤ c := by unfold c; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold E z
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem actualVolumeDelta {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    {a z E : ℝ} (ha : 0 < a) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop, ∀ target : Option ℝ,
      let m := M i
      let P := (m:ℝ)*(D i)^(2*a)
      let x := target.elim ((2:ℝ)^(-2*P))
        (fun t => (2:ℝ)^(-(P*smoothR m^(max (E+3) t + 2 + 1))))
      x + (2:ℝ)^(-2*(m:ℝ)^3) ≤ 1 := by
  filter_upwards [paperSlack hm hd ha hz hE] with i slack
  exact fun target => (slack target).1

theorem actualVolumeDistance {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {b : ℕ → ℝ} (hb : ∀ᶠ i in atTop, 1 ≤ b i)
    (hlog : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)))
    (E : ℝ) (target : Option ℝ) :
    ∀ᶠ i in atTop, ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
      (direction : (Fin k → Fin d) → ℂ), Four S (D i) (b i) (M i) direction →
      let P := (M i:ℝ)*(D i)^(2*exponent d k)
      let x := target.elim ((2:ℝ)^(-2*P))
        (fun t => (2:ℝ)^(-(P*smoothR (M i)^(max (E+3) t + 2 + 1))))
      Close S (D i) (1/2) x direction := by
  cases target with
  | none =>
    filter_upwards [fourBoth hm hd hr hl hk hdim hb hlog 1] with i h
    exact fun _ S y hy => (h S y hy).1
  | some t =>
    filter_upwards [fourBoth hm hd hr hl hk hdim hb hlog (max (E+3) t + 2 + 1)] with i h
    exact fun _ S y hy => (h S y hy).2

end Q484.TraceNext


