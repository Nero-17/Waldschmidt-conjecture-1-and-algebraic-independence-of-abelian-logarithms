import Q484.MovingCompare.OrbitLetterLoss
namespace Q484.TraceNext
open Q484.MovingCompare
set_option maxHeartbeats 3000000

private theorem sampleLoss {R W X Y : ℝ} {n : ℕ}
    (hr : 10 ≤ R) (hw : 1 ≤ W) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hx' : X ≤ 2^W) (hy' : Y ≤ 2^W) (hn : (n:ℝ) ≤ R) :
    X^n*((n+1:ℕ):ℝ)*Y^n ≤ (2:ℝ)^(2*R*W+R) := by
  have hlen : ((n+1:ℕ):ℝ) ≤ (2:ℝ)^R := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hn)
    rw [Real.rpow_natCast]
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [mul_right_comm, ← mul_pow]
  exact orbit_mul (Nat.cast_nonneg _) (orbit_power hx hy hx' hy' hw n hn) hlen

theorem actualSampleBudget {m len path : ℕ} {R W X H wave B size err mat U V Y : ℝ}
    (hm : 10 ≤ (m:ℝ)) (hr : 10 ≤ R) (hw : 1 ≤ W) (hsq : W*R^2 ≤ (m:ℝ)^2)
    (hlen : (len:ℝ) ≤ R) (hpath : (path:ℝ) ≤ R)
    (hx : 0 ≤ X) (hh : 0 ≤ H) (hv : 0 ≤ wave) (hb : 0 ≤ B)
    (hsize : 0 ≤ size) (he : 0 ≤ err) (hm₀ : 0 ≤ mat) (hu : 0 ≤ U) (huv : U = V)
    (hy : 0 ≤ Y)
    (hx' : X ≤ 2^W) (hh' : H ≤ 2^W) (hv' : wave ≤ 2^W) (hb' : B ≤ 2^W)
    (hs' : size ≤ 2^W) (he' : err ≤ 2^(-4*(W*R^2))) (hm' : mat ≤ 2^W)
    (hu' : U ≤ 2^((m:ℝ)^10)) (hy' : Y ≤ 2^W) :
    let L := W*R^2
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
    X*Y*(X^path*((path+1:ℕ):ℝ)*Y^path)*δ ≤ (2:ℝ)^(-L) := by
  intro L δ core cap digits big
  subst V
  have h₂ : (1:ℝ) ≤ 2 := by norm_num
  have h₂' : (0:ℝ) < 2 := by norm_num
  have hw₀ : 0 ≤ W := by linarith
  have hr₁ : 1 ≤ R := by linarith
  have hW := Real.one_le_rpow h₂ hw₀
  have hWL : W ≤ L := le_mul_of_one_le_right hw₀ (one_le_pow₀ hr₁)
  have hsum : W+W+(2*R*W+R) ≤ L := by
    unfold L
    have h₁ := mul_le_mul_of_nonneg_left hr hw₀
    have h₂₀ := mul_le_mul_of_nonneg_left hr (show 0 ≤ W*R by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hw (show 0 ≤ R by positivity)
    linarith
  have hdim := max_le hW hx'
  have hbase := orbit_mul hb hv' hb'
  have hscale := orbit_mul hy hx' hy'
  have hpower := sampleLoss hr hw (le_trans zero_le_one (le_max_left 1 X)) hsize hdim hs' hlen
  have hpower' := sampleLoss hr hw hx hy hx' hy' hpath
  have hM : 1 ≤ (m:ℝ) := by linarith
  have hL10 : L ≤ (m:ℝ)^10 := hsq.trans (pow_le_pow_right₀ hM (by decide : 2 ≤ 10))
  have hw10 := hWL.trans hL10
  have h10 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (m:ℝ)^10 by positivity)
  have h11 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (m:ℝ)^11 by positivity)
  rw [← pow_succ] at h10 h11
  norm_num at h10 h11
  have hcap : core ≤ cap := Real.rpow_le_rpow_of_exponent_le h₂
    (hL10.trans (pow_le_pow_right₀ hM (by decide)))
  have hcap1 : 1 ≤ cap := Real.one_le_rpow h₂ (by positivity)
  have hbig : cap+cap ≤ big := by
    unfold cap big
    rw [← mul_two, ← Real.rpow_add_one h₂'.ne']
    exact Real.rpow_le_rpow_of_exponent_le h₂ (by linarith only [h11, one_le_pow₀ hM (n := 11)])
  have hleft : X*(U*Y) ≤ cap :=
    (orbit_mul (by positivity) hx' (orbit_mul hy hu' hy')).trans
      (Real.rpow_le_rpow_of_exponent_le h₂ (by linarith))
  refine ⟨?_,?_,?_,hleft,by rw [mul_comm Y]; exact hleft,hcap,?_,?_,?_⟩
  · refine (orbit_mul (by positivity) hbase (orbit_mul he hpower he')).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le h₂ (by change W+W+(2*R*W+R+ -4*L) ≤ -2*L; linarith)
  · have hmat : max 1 |H*mat| ≤ (2:ℝ)^(W+W) := by
      rw [abs_of_nonneg (mul_nonneg hh hm₀)]
      exact max_le (Real.one_le_rpow h₂ (by positivity)) (orbit_mul hm₀ hh' hm')
    have hp := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 |H*mat|)) hmat len
    rw [← Real.rpow_mul_natCast h₂'.le] at hp
    refine (orbit_mul (by positivity) hbase hp).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le h₂ (by
      linarith [mul_le_mul_of_nonneg_left hlen hw₀])
  · refine (add_le_add ?_ hcap).trans hbig
    rw [sq]
    refine (orbit_mul hu (orbit_mul hy (orbit_mul hu (orbit_mul hx hx' hx') hu') hy') hu').trans ?_
    exact Real.rpow_le_rpow_of_exponent_le h₂ (by linarith)
  · have hcap2 : 2 ≤ cap := by
      simpa using Real.rpow_le_rpow_of_exponent_le h₂ (one_le_pow₀ hM (n := 11))
    exact (add_le_add le_rfl ((div_le_self h₂'.le (one_le_pow₀ h₂)).trans hcap2)).trans hbig
  · unfold cap digits
    rw [← Nat.cast_pow, Real.rpow_natCast]
  · refine (orbit_mul (by unfold δ; positivity)
      (orbit_mul (by positivity) hscale hpower') (le_refl δ)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le h₂ (by linarith)

end Q484.TraceNext
