import Q484.SingleCrystal.StreamPrincipalLossBound
import Q484.SingleCrystal.StreamPrincipalBudget
import Q484.SingleCrystal.StreamPrincipalLoss
import Q484.Scales.Absorption
namespace Q484.SingleCrystal
set_option maxHeartbeats 1600000

theorem streamPrincipalJoint {U M T bits waves rank dim j p t limit : ℕ}
    {opBound bound₀ B₁ large gap scale r δ : ℝ} {n : ℕ}
    (hs : 0 ≤ scale) (hr₀ : 0 ≤ r) (hlg : 0 ≤ large) (hg : 0 ≤ gap) (hlarge : large ≤ 2^t)
    (hgap : gap ≤ (2:ℝ)^(-(scale*r^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((n:ℝ)+1)+n+t+2+p+((t:ℝ)+t)*p))) :
    let loss := (waves:ℝ)*((1+2/(2:ℝ)^bits)*((p:ℝ)*((dim:ℝ)*large)^p*gap))
    ∀
    (ht : 3 ≤ t)
    (hlimit : t*(2*p+15)+1 ≤ limit) (hu : t*(2*p+15) ≤ 2^U)
    (hexp : 2*U+2*M+T+1 ≤ t)
    (hw : (waves:ℝ) ≤ 2^t) (hr : (rank:ℝ) ≤ 2^t)
    (hd : (dim:ℝ) ≤ 2^t) (hj : (j:ℝ) ≤ 2^t)
    (hop : 0 ≤ opBound) (ho : opBound ≤ 2^t)
    (hb : 0 ≤ bound₀) (hb' : bound₀ ≤ 2^t)
    (hc : 0 ≤ B₁) (hc' : B₁ ≤ 2^t),
    let R := ((waves:ℝ)*((1+2/(2:ℝ)^bits)*opBound) +
      (rank:ℝ)*(1+2/(2:ℝ)^bits)*(2^(2*U+2*M+T+1)+2/(2:ℝ)^bits)+loss) +
      (2^M+2/(2:ℝ)^bits)+(2^M+2/(2:ℝ)^bits)
    let coreBound := (waves:ℝ)*((1+2/(2:ℝ)^bits)*((j:ℝ)*B₁)^p)
    let budget := (2:ℝ)^(t*(2*p+15))
    let ε := (2:ℝ)^(-(scale*r^δ))
    0 ≤ ε ∧ (dim:ℝ)*R*((dim:ℝ)^n*((n+1:ℕ):ℝ)*R^n)*loss ≤ ε ∧
    ((dim:ℝ)*bound₀+1)^2*R+coreBound ≤ budget ∧
    1 ≤ budget ∧ budget+2/(2:ℝ)^(2^U:ℕ) ≤ 2^limit ∧ budget ≤ 2^(2^U:ℕ) := by

  intro loss ht hlimit hu hexp hw hr hd hj hop ho hb hb' hc hc' R coreBound budget ε
  have hl : loss ≤ 2^t := streamPrincipalLossBound (bits:=bits) (n:=n) (p:=p) (δ:=δ) hs hr₀ hlg hg hlarge hw hd hgap
  obtain ⟨hrb,_,hbudget,hc1,hcb,hb2⟩ := streamPrincipalBudget (bits:=bits) (U:=U) (M:=M) (T:=T) (p:=p) (limit:=limit)
    ht hlimit hu hexp hw hr hd hj hop ho hl hb hb' hc hc'
  have hlpos : 0 ≤ loss := by unfold loss; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hbr : R ≤ (2:ℝ)^((t*4:ℕ):ℝ) := by
    rw [Real.rpow_natCast,pow_mul]
    exact hrb
  obtain ⟨he,herr,_⟩ := streamPrincipalLoss (scale:=scale) (r:=r) (δ:=δ) (bits₀:=bits) (bits:=n) (length:=p)
    (waves:=waves) (dim:=dim) (D:=(t:ℝ)) (L:=(t:ℝ)) (W:=(t:ℝ))
    hR hlg hg (by rw [Real.rpow_natCast]; exact hd) hbr
    (by rw [Real.rpow_natCast]; exact hlarge) (by rw [Real.rpow_natCast]; exact hw) hgap
  exact ⟨he,herr,hbudget,hc1,hcb,hb2⟩
#print axioms streamPrincipalJoint
end Q484.SingleCrystal
