import Q484.SingleCrystal.StreamPrincipalLossBound
import Q484.SingleCrystal.StreamPrincipalBudget
import Q484.SingleCrystal.StreamPrincipalLoss
import Q484.Scales.Absorption
namespace Q484.SingleCrystal
set_option maxHeartbeats 1600000

theorem streamPrincipalSplit {U M T bits waves rank dim j p t wide limit : ℕ}
    {opBound bound₀ B₁ large gap scale r δ : ℝ} {n : ℕ}
    (hs : 0 ≤ scale) (hr₀ : 0 ≤ r) (hlg : 0 ≤ large) (hg : 0 ≤ gap) (hlarge : large ≤ 2^t)
    (hgap : gap ≤ (2:ℝ)^(-(scale*r^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((n:ℝ)+1)+n+t+2+p+((t:ℝ)+t)*p))) :
    let loss := (waves:ℝ)*((1+2/(2:ℝ)^bits)*((p:ℝ)*((dim:ℝ)*large)^p*gap))
    ∀
    (ht : 3 ≤ t) (hwiden : t ≤ wide)
    (hlimit : wide*(2*p+15)+1 ≤ limit) (hu : wide*(2*p+15) ≤ 2^U)
    (hexp : 2*U+2*M+T+1 ≤ t)
    (hw : (waves:ℝ) ≤ 2^t) (hr : (rank:ℝ) ≤ 2^t)
    (hd : (dim:ℝ) ≤ 2^t) (hj : (j:ℝ) ≤ 2^t)
    (hop : 0 ≤ opBound) (ho : opBound ≤ 2^t)
    (hb : 0 ≤ bound₀) (hb' : bound₀ ≤ 2^wide)
    (hc : 0 ≤ B₁) (hc' : B₁ ≤ 2^t),
    let R := ((waves:ℝ)*((1+2/(2:ℝ)^bits)*opBound) +
      (rank:ℝ)*(1+2/(2:ℝ)^bits)*(2^(2*U+2*M+T+1)+2/(2:ℝ)^bits)+loss) +
      (2^M+2/(2:ℝ)^bits)+(2^M+2/(2:ℝ)^bits)
    let coreBound := (waves:ℝ)*((1+2/(2:ℝ)^bits)*((j:ℝ)*B₁)^p)
    let budget := (2:ℝ)^(wide*(2*p+15))
    let ε := (2:ℝ)^(-(scale*r^δ))
    0 ≤ ε ∧ (dim:ℝ)*R*((dim:ℝ)^n*((n+1:ℕ):ℝ)*R^n)*loss ≤ ε ∧
    ((dim:ℝ)*bound₀+1)^2*R+coreBound ≤ budget ∧
    1 ≤ budget ∧ budget+2/(2:ℝ)^(2^U:ℕ) ≤ 2^limit ∧ budget ≤ 2^(2^U:ℕ) := by

  intro loss ht hwiden hlimit hu hexp hw hr hd hj hop ho hb hb' hc hc' R coreBound budget ε
  have hl : loss ≤ 2^t := streamPrincipalLossBound (bits:=bits) (n:=n) (p:=p) (δ:=δ) hs hr₀ hlg hg hlarge hw hd hgap
  have grow : (2:ℝ)^t ≤ 2^wide := pow_le_pow_right₀ (by norm_num) hwiden
  obtain ⟨hrb,_⟩ := streamPrincipalBudget (bits:=bits) (U:=U) (M:=M) (T:=T) (p:=p)
    (limit:=limit) (bound₀:=0) ht
    (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hwiden) 1) hlimit)
    ((Nat.mul_le_mul_right _ hwiden).trans hu) hexp hw hr hd hj hop ho hl le_rfl (by positivity) hc hc'
  obtain ⟨_,_,hbudget,hc1,hcb,hb2⟩ := streamPrincipalBudget (bits:=bits) (U:=U) (M:=M) (T:=T)
    (p:=p) (limit:=limit) (ht.trans hwiden) hlimit hu (hexp.trans hwiden) (hw.trans grow)
    (hr.trans grow) (hd.trans grow) (hj.trans grow) hop (ho.trans grow) (hl.trans grow) hb hb' hc (hc'.trans grow)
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
#print axioms streamPrincipalSplit
end Q484.SingleCrystal

