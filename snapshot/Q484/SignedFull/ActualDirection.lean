import Q484.SignedFull.ActualFrequencyBudget
import Q484.TraceNext.InstallNoise
import Q484.TraceNext.Tier
import Q484.SignedFull.SingleOrbitBoxes

namespace Q484.TraceNext
open Q484.Compression Q484.Readout Q484.MovingCompare Q484.ExtensionsFull
open Q484.Upper Q484.Stopping Q484.Scales Q484.Criterion Q484.Tensor Filter
open Q484.TraceFull Asymptotics Q484.Corners Q484.General Q484.Smooth
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem actualDirection {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 0 < k) {η E z : ℝ}
    (ha₀ : 0 < exponent d k) (hη : 0 < η) (hz : 0 < z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R₁ := smoothR m
    let R₀ := 2*R₁
    let ι := Fin k → Fin d
    let a₀ := exponent d k
    ∀ {N : ℕ} [NeZero N] (S : AddSubgroup (ι → ZMod N))
      (enum : Fin (d^k) ≃ ι) (target : Option ℝ),
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
    let δ := x+y
    let noise := (2:ℝ)^(Q*R₁^E)*δ+z'
    let tol := noise/2
    ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (full : Finset ρ)
      (M₀ : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : ι → ℂ) (H : ℝ)
      {W : Submodule ℚ (ι → ℚ)},
    N = m^k → S.index = m → satisfies S (deg i) η W →
    Metric.infDist (WithLp.toLp 2 (globalFullTransform M₀ h))
      (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ x →
    (∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H) → H ≤ 2^m →
    0 ≤ δ ∧ 0 ≤ tol ∧ (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤ tol ∧
    tol+tol = noise ∧ (∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H) ∧
    ∃ (w : ℕ) (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ),
      0 < w ∧ w ≤ d^k ∧ B * A = 1 ∧
      Function.LeftInverse (ColumnMap N B) (ColumnMap N A) ∧
      let t := 2*a₀*k
      let b := (S ⊔ (ColumnMap N A).range).index
      let X := fun j r => A (enum r) j
      FrequencyBudget S (ColumnMap N A).range b ∧
      (∀ j, X j ≠ 0) ∧ 0 < b ∧
      ∃ c : ℕ, Nonempty ((S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype)) ≃ Fin c) ∧
      c * N^w * b = N^(d^k) ∧ (Fintype.card (Fin c):ℝ) ≤ (2:ℝ)^(R₁^z) ∧ b ≤ m ∧
      2 ≤ auxU k m ∧ 1+w ≤ (auxU k m)^500 ∧
      (⌊deg i⌋₊:ℝ)^(η+t*(w:ℝ)) * (∏ j, ‖X j‖) ≤ (b:ℝ) ∧
      ∃ a : Fin w,
      let q := sideMultiplier (fun j => ‖X j‖) ⌊deg i⌋₊ t η
      (∀ j, 0 < q j) ∧
      let ε := (2 : ℝ)^(-(m:ℝ)^4)
      (∀ j, NeZero (N*q j)) ∧ ε / 3 ≤ ε ∧
      ∃ (u : Fin w → ℂ) (M : ℕ),
        (∀ j, (if j = a then tileRows b (∏ r, q r) else 1) * (N * q j) ≤ M) ∧
        (∀ j : ↥full, ∀ y ∈ gridFrequencySet N b q a,
          ‖gridLabelB full (fun _ => u) j y‖ + ((gridFrequencySet N b q a).card : ℝ)^2 *
            (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin w) * ∑ r, ‖(y r : ℂ)‖ ≤
            (2:ℝ)^(m^4)) ∧
        ∀ g, ‖globalFullTransform M₀ h g - ∑ j, (A g j : ℂ)*u j‖ +
          ((gridFrequencySet N b q a).card : ℝ)^2 * (3*ε) *
            (2*(M : ℝ)+1)^Fintype.card (Fin w) * ∑ j, ‖(A g j : ℂ)‖ ≤ δ := by
  filter_upwards [actualFrequencyGrid hm hdeg hr hlg k d hη,
    actualFrequencyBudget (floor_scale hm hdeg hr hlg) hk (d^k) hz,
    hm.eventually (eventually_ge_atTop 1), (smooth_top.comp hm).eventually (eventually_ge_atTop 2),
    hdeg.eventually (eventually_ge_atTop 1)] with i dir fee hm₀ hrad hdeg₀
  intro m R₁ R₀ ι a₀ N _ S enum target P Q x y z' δ noise tol ρ _ _ full M₀ h H W hN hi hw hdist ht hs
  obtain ⟨hx,hz',hQ⟩ := tierBounds (E := E) (R := R₁) (Nat.cast_nonneg m) hdeg₀ ha₀ target
  have hy : 0 ≤ y := by unfold y; positivity
  have hδ : 0 ≤ δ := add_nonneg hx hy
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm₀)
  have hscale := installNoise hm₁ (show 2 ≤ R₁ from hrad) hQ.1 hz.le hE hx hy hz'
  have htol : 0 ≤ tol := by unfold tol noise; positivity
  have hsmall (j : ι) : ‖globalFullTransform M₀ h j‖ + x ≤ (2:ℝ)^m :=
    (add_le_add le_rfl (le_add_of_nonneg_right hy)).trans ((ht j).trans hs)
  obtain ⟨w,A,B,hw₀,width,hBA,hsplit,hfreq,hv,hvol,c,cosets,hcoset,hcard,hdm,hbudget,rest⟩ :=
    dir S enum (WithLp.toLp 2 (globalFullTransform M₀ h)) x full hN hi hw hdist hsmall
  obtain ⟨ha,hd,hv',hbudget',hc⟩ :=
    fee (fun j r => A (enum r) j) η (2*a₀) hN width hcard hv hbudget
  exact ⟨hδ,htol,hscale,add_halves noise,ht,w,A,B,hw₀,width,hBA,hsplit,hfreq,hv',hvol,c,
    cosets,hcoset,hc,hdm,ha,hd,hbudget',rest⟩

end Q484.TraceNext
