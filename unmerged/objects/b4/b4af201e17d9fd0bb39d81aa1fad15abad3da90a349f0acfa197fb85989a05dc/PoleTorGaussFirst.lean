import Q484.HeightComplex.PoleTorGauss
import Q484.HeightFull.DivisionDistributionZero
namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid
variable {A F L : Type} [AddCommGroup A] [Field F] [Field L]
  {τ : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {log : A → ℂ}
attribute [local instance] MarkedArchSigmaData.group
set_option maxHeartbeats 1200000

theorem hpTorGaussFirst (d : MarkedArchSigmaData τ g₂ x y S log)
    (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0)
    (r s z t u v : ℂ) (w : ℤ × ℤ)
    (hr : d.proj r = d.emb a) (hs : d.proj s = d.emb b)
    (hz : z = r+s+d.Λ w) (ht : v = t+u+d.quasi w)
    (bi bj bk : F) (hi : τ bi = t-d.ζ r) (hj : τ bj = u-d.ζ s) (hk : τ bk = v-d.ζ z) :
    MarkedArchSigmaData.algebraicSlope g₂ x y a b = bi+bj-bk := by
  have he : d.proj (r+s) = d.emb (a+b) := by rw [map_add,hr,hs,map_add]
  have hn := d.nz _ _ he hab
  have hn' : S (r+s+d.Λ w) ≠ 0 := by
    obtain ⟨k,hk',eq⟩ := d.periods.shift w
    rw [eq]
    exact mul_ne_zero (mul_ne_zero hk' (Complex.exp_ne_zero _)) hn
  have q := d.periods.zeta_translation w (r+s) hn
  rw [(d.disc.ds _ (by simp) hn').deriv,(d.disc.ds _ (by simp) hn).deriv] at q
  have hq : d.ζ (r+s+d.Λ w) = d.ζ (r+s)+d.quasi w := by
    simpa only [mul_div_cancel_right₀ _ hn',mul_div_cancel_right₀ _ hn,
      mul_div_cancel_left₀ _ hn',mul_div_cancel_left₀ _ hn] using q
  apply τ.injective
  rw [← d.slopeValue a b r s hr hs ha hb,coverSlope_eq d.disc d.periods.simple _ _
    (d.nz _ _ hr ha) (d.nz _ _ hs hb) hn,map_sub,map_add,hi,hj,hk,hz,ht,hq]
  ring

#print axioms hpTorGaussFirst
end Q484.Height

