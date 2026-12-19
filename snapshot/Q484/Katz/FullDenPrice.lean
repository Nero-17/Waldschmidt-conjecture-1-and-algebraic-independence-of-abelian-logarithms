import Q484.CrystalFull.JetHeightLog
namespace Q484.Katz
open Real Q484.CrystalFull

theorem entry77FullDenPrice (d₀ r₀ k D H : ℕ) (hd : 0 < d₀) (hr : 0 < r₀) :
    log ((r₀^(D+H*k)*(H.factorial*d₀^H) : ℕ) : ℝ) ≤
      (H:ℝ)*log ((H:ℝ)+2)+(log r₀+log d₀)*((k:ℝ)+1)*((D:ℝ)+H) := by
  have h := jetHeight_log_den d₀ r₀ 1 (D+H*k) H hd hr one_pos
  rw [mul_one,Nat.cast_one,log_one,zero_add,Nat.cast_add,Nat.cast_mul H k] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [mul_assoc (log _ + log _)]
  apply mul_le_mul_of_nonneg_left
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Nat.cast_nonneg (α:=ℝ) k)]
  · exact add_nonneg (log_nonneg (by exact_mod_cast hr)) (log_nonneg (by exact_mod_cast hd))

theorem entry77FullDenPriceMul (d₀ r₀ k D H b₀ : ℕ) (hd : 0 < d₀) (hr : 0 < r₀) (hb : 0 < b₀) :
    log ((b₀*(r₀^(D+H*k)*(H.factorial*d₀^H)) : ℕ) : ℝ) ≤
      log b₀ + ((H:ℝ)*log ((H:ℝ)+2)+(log r₀+log d₀)*((k:ℝ)+1)*((D:ℝ)+H)) := by
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  exact add_le_add le_rfl (entry77FullDenPrice d₀ r₀ k D H hd hr)
#print axioms entry77FullDenPrice
#print axioms entry77FullDenPriceMul
end Q484.Katz
