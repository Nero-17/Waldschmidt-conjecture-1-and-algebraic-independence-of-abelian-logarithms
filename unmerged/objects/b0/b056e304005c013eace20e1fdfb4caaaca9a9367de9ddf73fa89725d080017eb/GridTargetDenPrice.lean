import Q484.Katz.FullDenPrice
namespace Q484.Katz
open Real Q484.CrystalFull
set_option maxHeartbeats 2000000

theorem entry77GridTargetDenPrice (d₀ r₀ k s g : ℕ)
    (hd : 0 < d₀) (hr : 0 < r₀) (hs : 0 < s) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ bits H D J z : ℕ, 0 < z →
    let den := r₀^(D+H*k)*(H.factorial*d₀^H)
    let D' := D+(D+H*k)
    let b' := (2^bits*den)*(s*g)^J*J.factorial*z^(D'+J*3)
    log (b':ℝ) ≤ C*(1+(bits:ℝ)+H+D+J)*(1+log (2+(H:ℝ)+D+J)+log z) := by
  let A := (log r₀+log d₀)*((k:ℝ)+1)
  let B := log ((s*g:ℕ):ℝ)
  have ha : 0 ≤ A := mul_nonneg (add_nonneg (log_nonneg (by exact_mod_cast hr))
    (log_nonneg (by exact_mod_cast hd))) (by positivity)
  have hb : 0 ≤ B := log_nonneg (by exact_mod_cast Nat.mul_pos hs hg)
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨log 2 + 1 + A + 1 + 2*B + ((k:ℝ)+3),by positivity,?_⟩
  intro bits H D J z hz den D' b'
  let X := 1+(bits:ℝ)+H+D+J
  let Y := 1+log (2+(H:ℝ)+D+J)+log z
  have hl := log_nonneg (show 1 ≤ 2+(H:ℝ)+D+J by linarith only
    [Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) J])
  have hZ := log_nonneg (show 1 ≤ (z:ℝ) by exact_mod_cast hz)
  have hy : 1 ≤ Y := by unfold Y; linarith
  have hX : 0 ≤ X := by unfold X; positivity
  have hx : X ≤ X*Y := le_mul_of_one_le_right hX hy
  have hH : (H:ℝ) ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) bits,Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) J]
  have hJ : (J:ℝ) ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) bits,Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) H]
  have hD : (D:ℝ)+H ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) bits,Nat.cast_nonneg (α:=ℝ) J]
  have ht : (bits:ℝ) ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) J]
  have small (n : ℕ) (hn : (n:ℝ) ≤ X) (hu : (n:ℝ)+2 ≤ 2+(H:ℝ)+D+J) :
      (n:ℝ)*log ((n:ℝ)+2) ≤ X*Y := by
    apply mul_le_mul hn _ (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])) hX
    exact (log_le_log (by positivity) hu).trans (by unfold Y; linarith)
  have h₀ := entry77FullDenPriceMul d₀ r₀ k D H (2^bits) hd hr (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h₀
  have h₁ := jetHeight_log_den 1 (s*g) 1 J J one_pos (Nat.mul_pos hs hg) one_pos
  simp only [one_pow,mul_one,Nat.cast_one,log_one,zero_add,add_zero] at h₁
  have he : ((D'+J*3:ℕ):ℝ) ≤ ((k:ℝ)+3)*X := by
    unfold D' X
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) H,
      Nat.cast_nonneg (α:=ℝ) bits,Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) bits),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) D),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) J)]
  have hp : 0 < den := by unfold den; positivity
  unfold b'
  rw [mul_assoc (2^bits*den) _ J.factorial,Nat.cast_mul,log_mul (by positivity) (by positivity),
    Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow z,log_pow]
  refine (add_le_add (add_le_add h₀ h₁) (mul_le_mul he (show log z ≤ Y by unfold Y; linarith) hZ
    (mul_nonneg (by positivity) hX))).trans ?_
  have cH := small H hH (by linarith [Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) J])
  have cJ := small J hJ (by linarith [Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) D])
  have cB := mul_le_mul_of_nonneg_left (add_le_add (hJ.trans hx) (hJ.trans hx)) hb
  have cA := mul_le_mul_of_nonneg_left (hD.trans hx) ha
  have ct := mul_le_mul_of_nonneg_right (ht.trans hx) h₂
  change _ ≤ (log 2 + 1 + A + 1 + 2*B + ((k:ℝ)+3))*X*Y
  linarith only [cH,cJ,cB,cA,ct]
#print axioms entry77GridTargetDenPrice
end Q484.Katz
