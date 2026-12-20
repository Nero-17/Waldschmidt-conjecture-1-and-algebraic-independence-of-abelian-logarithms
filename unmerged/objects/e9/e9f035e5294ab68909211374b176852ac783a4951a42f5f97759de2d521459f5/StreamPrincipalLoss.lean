import Q484.SingleCrystal.DyadicPrincipal
namespace Q484.SingleCrystal
open Real
set_option maxHeartbeats 900000
private theorem streamNatExp (n : ℕ) : ((n+1:ℕ):ℝ) ≤ (2:ℝ)^(n:ℝ) := by
  rw [Real.rpow_natCast]
  exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self n)
theorem streamPrincipalLoss {dim bits length waves bits₀ : ℕ}
    {R large gap D E L W scale r δ : ℝ}
    (hR : 0 ≤ R) (hl : 0 ≤ large) (hg : 0 ≤ gap)
    (hd : (dim:ℝ) ≤ (2:ℝ)^D) (he : R ≤ (2:ℝ)^E)
    (hL : large ≤ (2:ℝ)^L) (hw : (waves:ℝ) ≤ (2:ℝ)^W)
    (hgap : gap ≤ (2:ℝ)^(-(scale*r^δ) -
      ((D+E)*((bits:ℝ)+1)+bits+W+2+length+(D+L)*length))) :
    let ε := (2:ℝ)^(-(scale*r^δ))
    let loss := (waves:ℝ) * ((1+2/(2:ℝ)^bits₀) *
      ((length:ℝ) * ((dim:ℝ)*large)^length * gap))
    0 ≤ ε ∧ (dim:ℝ)*R*((dim:ℝ)^bits*((bits+1:ℕ):ℝ)*R^bits)*loss ≤ ε ∧
      ε ≤ (2:ℝ)^(-(scale*r^δ)) := by
  dsimp only
  refine ⟨by positivity, ?_, le_rfl⟩
  have hb : 1+2/(2:ℝ)^bits₀ ≤ (2:ℝ)^(2:ℝ) := by
    have h := div_le_self (show (0:ℝ) ≤ 2 by norm_num)
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=bits₀))
    norm_num
    linarith
  have hn : (length:ℝ) ≤ (2:ℝ)^(length:ℝ) :=
    le_trans (by exact_mod_cast Nat.le_succ length) (streamNatExp length)
  have ht : (0:ℝ) < 2 := by norm_num
  calc
    _ ≤ (2:ℝ)^D * 2^E * ((2^D)^bits * 2^(bits:ℝ) * (2^E)^bits) *
        (2^W * (2^(2:ℝ) * (2^(length:ℝ) * (2^D * 2^L)^length *
        2^(-(scale*r^δ)-((D+E)*((bits:ℝ)+1)+bits+W+2+length+(D+L)*length))))) := by
          have := streamNatExp bits
          gcongr
    _ = _ := by
      simp only [← Real.rpow_add ht, ← Real.rpow_mul_natCast ht.le]
      congr 1
      ring
#print axioms streamPrincipalLoss
end Q484.SingleCrystal
