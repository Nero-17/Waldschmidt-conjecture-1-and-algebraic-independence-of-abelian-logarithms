import Q484.Katz.Entry77RightMassScale
import Q484.HeightFull.ChosenGridMass
import Q484.Scales.CoordinateInitial
namespace Q484.Katz
open Q484.Stopping Q484.Scales Q484.HeightGrid Filter
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem entry77MassCore (V : Type) [Fintype V] {R S B right : ℝ}
    {degree d₀ X k : ℕ} (hr : 8 ≤ R) (hs : 1 ≤ S)
    (hv : (Fintype.card V:ℝ) ≤ R) (hk : (k:ℝ) ≤ R)
    (hd : (degree:ℝ) ≤ S) (hd₀ : d₀ ≤ degree)
    (he : (degree:ℝ)+1 ≤ Real.exp (R^2)) (hx : (X:ℝ) ≤ Real.exp R)
    (hb : 0 ≤ B) (hB : B ≤ Real.exp S) (hri : Real.log right ≤ S) :
    let mass₀ := (X:ℝ) * (gridMassFactor V degree *
      max (B * ((degree+1:ℕ):ℝ)^d₀) right)
    (max 1 mass₀)^k ≤ Real.exp (S*R^5) := by
  intro mass₀
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have hs0 := zero_lt_one.trans_le hs
  have hre : right ≤ Real.exp S := by
    by_cases h : 0 < right
    · exact (Real.log_le_iff_le_exp h).mp hri
    exact (le_of_not_gt h).trans (Real.exp_pos _).le
  have hgrid : gridMassFactor V degree ≤ Real.exp (3*(S*R^3)) := by
    unfold gridMassFactor
    rw [add_comm 1 (degree:ℝ)]
    refine (show _ ≤ Real.exp (R^2)^Fintype.card V *
      (Real.exp (R^2)^Fintype.card V * (Real.exp (R^2)^degree)^Fintype.card V) by gcongr).trans ?_
    simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_right hv (sq_nonneg R)
    have h₂ := mul_le_mul hv (mul_le_mul_of_nonneg_right hd (sq_nonneg R))
      (by positivity) hr0.le
    linarith only [h₁,h₂,le_mul_of_one_le_left (show 0 ≤ R^3 by positivity) hs]
  have hmax : max (B * ((degree+1:ℕ):ℝ)^d₀) right ≤ Real.exp (S+S*R^2) := by
    apply max_le _ (hre.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))))
    rw [Nat.cast_add,Nat.cast_one,Real.exp_add]
    refine mul_le_mul hB ((pow_le_pow_left₀ (by positivity) he d₀).trans ?_)
      (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hd₀).trans hd) (sq_nonneg _))
  have hm : max 1 mass₀ ≤ Real.exp (S*R^4) := by
    refine max_le (Real.one_le_exp (by positivity)) ?_
    refine (mul_le_mul hx (mul_le_mul hgrid hmax
      (le_max_of_le_left (by positivity)) (Real.exp_pos _).le)
      (mul_nonneg (by unfold gridMassFactor; positivity)
        (le_max_of_le_left (by positivity))) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have h₁ : R ≤ S*R^3 := (le_self_pow₀ hr1 (by decide : (3:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hs)
    have h₂ : S ≤ S*R^3 := le_mul_of_one_le_right hs0.le (one_le_pow₀ hr1)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 2 ≤ 3)) hs0.le
    linarith only [h₁,h₂,h₃,hs,mul_le_mul_of_nonneg_left hr (show 0 ≤ S*R^3 by positivity)]
  refine (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hm k).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ S*R^4)).trans_eq (by ring)

private theorem entry77OpCore {S R y mass : ℝ} {X k degree L t : ℕ}
    (hr : 8 ≤ R) (hs : 1 ≤ S) (hx : (X:ℝ) ≤ Real.exp R)
    (hk : (k:ℝ) ≤ R) (hl : (L:ℝ) ≤ R) (hd : (degree:ℝ) ≤ S)
    (hy : max 1 y ≤ Real.exp (R^2)) (hm : 0 ≤ mass) (hb : mass ≤ Real.exp (S*R^5))
    (ht : S*R^8 < (t:ℝ)+1) :
    (1+(X:ℝ)*mass)^L * (max 1 y)^(L*(k*degree)) ≤ (2:ℝ)^t := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have hs0 := zero_lt_one.trans_le hs
  have h₁ : R ≤ S*R^5 := (le_self_pow₀ hr1 (by decide : (5:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hs)
  have hbase : 1+(X:ℝ)*mass ≤ Real.exp (3*(S*R^5)) := by
    have h := mul_le_mul hx hb hm (Real.exp_pos _).le
    rw [← Real.exp_add] at h
    have e : 2 ≤ Real.exp (S*R^5) := by linarith [Real.add_one_le_exp (S*R^5)]
    calc
      _ ≤ Real.exp (S*R^5) * Real.exp (R+S*R^5) := by
        linarith only [h, Real.one_le_exp (show 0 ≤ R+S*R^5 by positivity),
          mul_le_mul_of_nonneg_right e (Real.exp_pos (R+S*R^5)).le]
      _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith only [h₁]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase L)
    (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hy _)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  have hlog : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hnat : (2:ℝ)^t = Real.exp ((t:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [hnat, Real.exp_le_exp,Nat.cast_mul,Nat.cast_mul]
  have h₂ : (L:ℝ)*((k:ℝ)*degree)*R^2 ≤ S*R^4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hl
      (mul_le_mul hk hd (by positivity) hr0.le) (by positivity) hr0.le) (sq_nonneg R)).trans_eq ?_
    ring
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 6)) hs0.le
  have h₄ : 16 ≤ R^2 := by nlinarith
  linarith only [ht,h₂,h₃,mul_le_mul_of_nonneg_right hl (show 0 ≤ 3*(S*R^5) by positivity),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ S*R^6 by positivity),
    one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hr1 (n:=6)),
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) t)]

theorem entry77MassScale {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    (V : Type) [Fintype V] (k A u : ℕ) (r : ℝ) (hu : 45 ≤ u) (hr : (u:ℝ)+8 ≤ r) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    ∀ (degree d₀ X grid : ℕ) (B right : ℝ), d₀ ≤ degree →
    (degree:ℝ) ≤ (m:ℝ)*R^u → degree ≤ m^A → grid ≤ m^A →
    X ≤ 2^(auxU k m / 2) → 0 ≤ B → B ≤ Real.exp ((m:ℝ)*R^u) →
    Real.log right ≤ (m:ℝ)*R^45 →
    let mass₀ := (X:ℝ) * (gridMassFactor V degree *
      max (B * ((degree+1:ℕ):ℝ)^d₀) right)
    let mass := (max 1 mass₀)^k
    mass ≤ Real.exp ((m:ℝ)*R^(u+5)) ∧
    (1+(X:ℝ)*mass)^(k*(3*2^k)) * (max 1 (grid:ℝ))^(k*(3*2^k)*(k*degree)) ≤
      (2:ℝ)^⌊(m:ℝ)*R^r⌋₊ := by
  filter_upwards [target_passive_scale paper A 1 1, paper.m_top.eventually (eventually_ge_atTop 1),
    (paper.U_R k 1 zero_lt_one).def zero_lt_one,
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (k:ℝ)),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop ((k*(3*2^k):ℕ):ℝ)),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (Fintype.card V:ℝ))]
    with i he hm ha hR hk hl hv
  intro m R degree d₀ X grid B right hd₀ hd hdegree hg hX hb hB hri mass₀ mass
  have hr8 : 8 ≤ R := hR
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have hs : 1 ≤ (m:ℝ)*R^u := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ m from hm)) (one_le_pow₀ hr1)
  have he' : 1+(1:ℕ)*(1*(((m^A:ℕ):ℝ)+((m^A:ℕ):ℝ)*(↑(m*⌈R⌉₊^(A+65)):ℝ))) ≤ Real.exp (R^2) := he.2.2.1
  have hp : 1+((m^A:ℕ):ℝ) ≤ Real.exp (R^2) := by
    push_cast at he' ⊢
    linarith [show 0 ≤ (m:ℝ)^A*((m:ℝ)*(⌈R⌉₊:ℝ)^(A+65)) by positivity]
  have hde : (degree:ℝ)+1 ≤ Real.exp (R^2) := by
    rw [add_comm]
    exact (add_le_add le_rfl (Nat.cast_le.mpr hdegree)).trans hp
  have hy : max 1 (grid:ℝ) ≤ Real.exp (R^2) :=
    max_le (Real.one_le_exp (sq_nonneg _))
      ((Nat.cast_le.mpr hg).trans ((le_add_of_nonneg_left zero_le_one).trans hp))
  have hx : (X:ℝ) ≤ Real.exp R := by
    have hU : (auxU k m:ℝ) ≤ R := by
      rw [Real.rpow_one,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
        Nat.abs_cast, abs_of_pos (smoothR_pos _), one_mul] at ha
      exact ha
    refine (Nat.cast_le.mpr hX).trans ?_
    rw [Nat.cast_pow,Nat.cast_ofNat]
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
    exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hU
  have hmass : mass ≤ Real.exp ((m:ℝ)*R^u*R^5) :=
    entry77MassCore V hr8 hs hv hk hd hd₀ hde hx hb hB
      (hri.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hu) (Nat.cast_nonneg _)))
  refine ⟨by rw [pow_add,← mul_assoc]; exact hmass,?_⟩
  apply entry77OpCore hr8 hs hx hk hl hd hy (by unfold mass; positivity) hmass
  refine lt_of_le_of_lt ?_ (Nat.lt_floor_add_one _)
  rw [mul_assoc, ← pow_add, ← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1
    (by push_cast; exact hr)) (Nat.cast_nonneg _)
#print axioms entry77MassScale
end Q484.Katz
