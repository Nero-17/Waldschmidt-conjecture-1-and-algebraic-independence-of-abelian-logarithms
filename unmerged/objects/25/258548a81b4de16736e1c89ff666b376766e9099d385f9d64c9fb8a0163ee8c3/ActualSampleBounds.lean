import Q484.SignedFull.ActualSampleNoise
import Q484.SignedFull.ActualSampleBudget
namespace Q484.TraceNext
open Q484.Scales Filter Asymptotics
set_option maxHeartbeats 3000000

theorem actualSampleBounds {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {a z E : ℝ} (ha : 0 < a) (hz : 41 ≤ z) (hE : 6*z+1 ≤ E) (t : ℝ) :
    ∀ᶠ i in atTop,
    let m := M i
    let R := smoothR m
    let P := (m:ℝ)*D i^(2*a)
    let W := P*R^(max (E+3) t)
    let L := W*R^2
    let x := (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1)))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let noise := (2:ℝ)^(P*R^E)*(x+y)+x
    ∀ {len path : ℕ} {X H wave B size err mat U V Y : ℝ},
    (len:ℝ) ≤ R → (path:ℝ) ≤ R →
    0 ≤ X → 0 ≤ H → 0 ≤ wave → 0 ≤ B → 0 ≤ U → U = V → 0 ≤ Y →
    X ≤ 2^W → H ≤ 2^W → wave ≤ 2^W → B ≤ 2^W → Y ≤ 2^W →
    U ≤ 2^((m:ℝ)^10) →
    size = max 1 ((2:ℝ)^(P*(2*R)^(2*(z+1)+1))) + noise →
    err = noise → mat = (2:ℝ)^(P*R^(3*(2*z)+1)) →
    let δ := (2:ℝ)^(-2*L)
    let core := (2:ℝ)^L
    let cap := (2:ℝ)^((m:ℝ)^11)
    let digits := m^11
    let big := (2:ℝ)^((m:ℝ)^12)
    wave*B*((max 1 X)^len*((len+1:ℕ):ℝ)*size^len*err) ≤ δ ∧
    wave*B*(max 1 |H*mat|)^len ≤ core ∧
    X^2*U*Y*V + core ≤ big ∧
    X*(U*Y) ≤ cap ∧ X*(Y*V) ≤ cap ∧ core ≤ cap ∧
    cap+2/(2:ℝ)^digits ≤ big ∧ cap ≤ (2:ℝ)^digits ∧
    X*Y*(X^path*((path+1:ℕ):ℝ)*Y^path)*δ ≤ (2:ℝ)^(-(P*R^t)) := by
  filter_upwards [actualSampleNoise hm hd hr hl ha hz hE t] with i h
  intro m R P W L x y noise len path X H wave B size err mat U V Y hlen hpath hx hh hv hb hu huv hy
    hx' hh' hv' hb' hy' hu' hs he hmat δ core cap digits big
  obtain ⟨hm₀,hr₀,hw,hsq,ht,hn,hn',hs',hm'⟩ := h
  subst size err mat
  have hn₀ : 0 ≤ noise := hn
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ :=
    actualSampleBudget hm₀ hr₀ hw hsq hlen hpath hx hh hv hb
      (add_nonneg (zero_le_one.trans (le_max_left _ _)) hn₀) hn₀ (by positivity)
      hu huv hy hx' hh' hv' hb' hs' hn' hm' hu' hy'
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht))⟩

end Q484.TraceNext
