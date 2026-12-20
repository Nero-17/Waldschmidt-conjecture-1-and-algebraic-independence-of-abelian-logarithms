import Q484.HeightFull.LongBallLine
import Q484.HeightFull.LongBallAffine
import Q484.HeightFull.LongBallVieta
import Q484.HeightFull.LongBallVietaNorm
import Q484.HeightFull.LongBallNeg
import Q484.Crystal.AffineChart
namespace Q484.Height
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 2500000
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)

theorem longBallChart (x y : K) (h : W.Nonsingular x y) (hy : y ≠ 0) :
    1/y = (x/y)^3+W.a₂*(x/y)^2*(1/y)+W.a₄*(x/y)*(1/y)^2+W.a₆*(1/y)^3-
      W.a₁*(x/y)*(1/y)-W.a₃*(1/y)^2 := by
  field_simp
  linear_combination (equation_iff _ _).mp h.1

include h₁ h₂ h₃ h₄ h₆ in
theorem longBallStep {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (x y u v : K) (h : W.Nonsingular x y) (k : W.Nonsingular u v)
    (hy : y ≠ 0) (hv : v ≠ 0) (same : x=u → y=v) (hn : ¬(x=u ∧ y=W.negY u v))
    (hz : ‖x/y‖ ≤ r) (hw : ‖1/y‖ ≤ r^3) (hu : ‖u/v‖ ≤ r) (hv' : ‖1/v‖ ≤ r^3) :
    let s := W.slope x u y v
    let X := W.addX x u s
    let Y := W.addY x u y s
    Y ≠ 0 ∧ ‖1/Y‖ ≤ r^3 ∧ ‖X/Y-x/y-u/v‖ ≤ r^2 := by
  intro s X Y
  obtain ⟨l,c,hl,hc,p,q,der⟩ := longBallLine W h₁ h₂ h₃ h₄ h₆ hr hr1
    _ _ _ _ hz hw hu hv' (longBallChart W x y h hy) (longBallChart W u v k hv)
  obtain ⟨cn,hs⟩ := longBallAffine W x y u v l c h hy hv same hn p q
    (fun e => by rw [← e,← same e] at der; exact der)
  obtain ⟨hd,estimate⟩ := longBallVietaNorm W h₁ h₂ h₃ h₄ h₆ hr hr1 l c hl hc
  obtain ⟨ny,inc,sum⟩ := longBallVieta W x y u v l c h k hy hv hn p q cn hs hd
  obtain ⟨err,bz,bw⟩ := estimate _ _ _ _ hz hu inc sum
  obtain ⟨n,b,e⟩ := longBallNeg W h₁ h₃ hr hr1 X (W.negAddY x u y s) ny bz bw
  refine ⟨n,b,?_⟩
  have sub {a b : K} (ha : ‖a‖ ≤ r^2) (hb : ‖b‖ ≤ r^2) : ‖a-b‖ ≤ r^2 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
  have hb := sub e err
  convert hb using 2
  change X/Y-x/y-u/v = X/Y + X/W.negAddY x u y s - (X/W.negAddY x u y s + x/y + u/v)
  ring
#print axioms longBallStep
end Q484.Height

