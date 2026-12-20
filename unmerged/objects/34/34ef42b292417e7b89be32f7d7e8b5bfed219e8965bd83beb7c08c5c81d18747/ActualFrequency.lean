import Q484.TraceNext.DirectionGrid
import Q484.Readout.LabelGrid
namespace Q484.TraceNext
open Q484.Compression Q484.Readout Q484.MovingCompare Q484.ExtensionsFull
open Q484.Upper Q484.Stopping Q484.Scales Q484.Criterion Q484.Tensor Filter
open Q484.TraceFull Asymptotics
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem actualFrequencyGrid {m : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (m i : ℝ)))
    (k l : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, let ι := Fin k → Fin l
    ∀ {N : ℕ} [NeZero N] {W : Submodule ℚ (ι → ℚ)}
      (S : AddSubgroup (ι → ZMod N)) (enum : Fin (l^k) ≃ ι)
      (x : EuclideanSpace ℂ ι) (δ : ℝ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (full : Finset ρ),
      N = m r ^ k → S.index = m r → satisfies S (D r) η W →
      Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ δ →
      (∀ i, ‖x i‖ + δ ≤ (2 : ℝ)^(m r)) →
      ∃ (w : ℕ) (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ),
      0 < w ∧ w ≤ l^k ∧ B * A = 1 ∧
      Function.LeftInverse (ColumnMap N B) (ColumnMap N A) ∧
      let t := 2 * exponent l k * k
      let d := (S ⊔ (ColumnMap N A).range).index
      let X := fun j i => A (enum i) j
      FrequencyBudget S (ColumnMap N A).range d ∧
      (∀ j, X j ≠ 0) ∧ 0 < d ∧
      ∃ c : ℕ, Nonempty ((S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype)) ≃ Fin c) ∧
      c * N^w * d = N^(l^k) ∧ c ≤ N^(l^k) ∧ d ≤ m r ∧
      (⌊D r⌋₊:ℝ)^(η+t*(w:ℝ)) * (∏ j, ‖X j‖) ≤ (d:ℝ) ∧
      ∃ a : Fin w,
      let q := sideMultiplier (fun j => ‖X j‖) ⌊D r⌋₊ t η
      (∀ i, 0 < q i) ∧
      let ε := (2 : ℝ)^(-(m r : ℝ)^4)
      (∀ i, NeZero (N*q i)) ∧ ε / 3 ≤ ε ∧
      ∃ (u : Fin w → ℂ) (M : ℕ),
        (∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M) ∧
        (∀ j : ↥full, ∀ y ∈ gridFrequencySet N d q a,
          ‖gridLabelB full (fun _ => u) j y‖ + ((gridFrequencySet N d q a).card : ℝ)^2 *
            (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin w) * ∑ i, ‖(y i : ℂ)‖ ≤
            (2:ℝ)^((m r)^4)) ∧
        ∀ i, ‖x i - ∑ j, (A i j : ℂ)*u j‖ +
          ((gridFrequencySet N d q a).card : ℝ)^2 * (3*ε) *
            (2*(M : ℝ)+1)^Fintype.card (Fin w) * ∑ j, ‖(A i j : ℂ)‖ ≤
              δ + (2 : ℝ)^(-2*(m r : ℝ)^3) := by
  filter_upwards [directionGrid hm hd hr hl k l hη] with r dir
  intro ι N _ W S enum x δ ρ _ _ full hN hi hs hdist hx
  obtain ⟨w,A,B,hw,width,hBA,hsplit,hfreq,hv,hvol,hcoset,hcard,hdm,hbudget,a,hq,u,M,
    hwidth,hlimit,hcost⟩ := dir S enum x δ hN hi hs hdist hx
  let C := S ⧸ ((S ⊓ (ColumnMap N A).range).comap S.subtype)
  letI : Fintype C := Fintype.ofFinite C
  let e := Fintype.equivFin C
  refine ⟨w,A,B,hw,width,hBA,hsplit,hfreq,hv,hvol,Fintype.card C,⟨e⟩,?_,?_,hdm,
    hbudget,a,hq,fun i => ⟨(Nat.mul_pos (NeZero.pos N) (hq i)).ne'⟩,?_,u,M,
    hwidth,fun _ => hlimit,hcost⟩
  · simpa only [Fintype.card_fin] using hcoset e
  · simpa only [Fintype.card_fin] using hcard e
  · have hε : 0 ≤ (2:ℝ)^(-(m r:ℝ)^4) := by positivity
    linarith

end Q484.TraceNext
