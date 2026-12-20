import Q484.CompareFull.PrincipalNorm
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

private theorem manyNormBudget {R m : ℝ} {d n J N T c a : ℕ} {B b : ℝ}
    (hm : 1 ≤ m) (hR : 10 ≤ R) (hlog : 10 ≤ R * Real.log 2)
    (hd : (d:ℝ) ≤ m) (hn : (n:ℝ) ≤ R) (hJ : (J:ℝ) ≤ m*R^41)
    (hT : (T:ℝ) ≤ m*R^41) (hc : (c:ℝ) ≤ 2*R) (ha : (a:ℝ) ≤ R)
    (hb : 1 ≤ B) (hb' : 0 ≤ b)
    (hj : (J:ℝ)+d+1+J ≤ Real.exp (R^2))
    (hB : (d:ℝ)*B+B+1 ≤ Real.exp (R^2)) (hN : (N:ℝ) ≤ Real.exp (R^2))
    (hb₁ : b ≤ Real.exp (R^2)) :
    let H := R^2
    let z := (2:ℝ)^(m*R^45)
    (∀ f : ℕ, f ≤ (J^d*N^d)^n →
      (f:ℝ)*(Real.exp ((J:ℝ)*H)^n * simplexLoss d J B^n) ≤ z) ∧
    (T:ℝ)*(1+(c:ℝ)*((a:ℝ)*(Real.exp H)^n*b))^T ≤ z ∧
    Real.exp ((J:ℝ)*H) ≤ z := by
  intro H z
  have hr : 1 ≤ R := by linarith
  have hr₀ : 0 ≤ R := by linarith
  have hH : 0 ≤ H := sq_nonneg _
  have h₁ : 1 ≤ R^3 := one_le_pow₀ hr
  have h₂ : 1 ≤ m*R^41 := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hr)
  have h₃ : H ≤ R^3 := pow_le_pow_right₀ hr (by decide : 2 ≤ 3)
  have hcap : Real.exp (10*(m*R^41)*R^3) ≤ z := by
    unfold z
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
    convert mul_le_mul_of_nonneg_right hlog (show 0 ≤ m*R^44 by positivity) using 1 <;> ring
  refine ⟨?_,?_,?_⟩
  · intro f hf
    have hj' : (J:ℝ) ≤ Real.exp H := by unfold H; linarith
    have hc' := (Nat.cast_le (α:=ℝ) |>.mpr hf).trans
      (target_passive_card (d:=d) (n:=n) hH hj' hN)
    have hs := target_simplex_loss hb hH hj hB
    have hpos : 0 ≤ simplexLoss d J B := by unfold simplexLoss; positivity
    refine (mul_le_mul hc' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hs n)
      (by positivity : 0 ≤ Real.exp ((J:ℝ)*H)^n)) (by positivity) (by positivity)).trans
      (le_trans ?_ hcap)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hd' := hd.trans (le_mul_of_one_le_right (by linarith : 0 ≤ m) (one_le_pow₀ hr (n:=41)))
    convert mul_le_mul_of_nonneg_right (mul_le_mul
      (show 2*(d:ℝ)+4*J ≤ 10*(m*R^41) by linarith) hn (by positivity) (by positivity)) hH
      using 1 <;> unfold H <;> ring
  · have hsmall : 2*R ≤ Real.exp H := by
      unfold H
      nlinarith [Real.add_one_le_exp (R^2)]
    have hE : 1 ≤ Real.exp H := Real.one_le_exp_iff.mpr hH
    have hbase : 1+(c:ℝ)*((a:ℝ)*(Real.exp H)^n*b) ≤ Real.exp (6*R^3) := by
      calc
        _ ≤ Real.exp H * (Real.exp H * (Real.exp H * (Real.exp H * Real.exp H ^ n * Real.exp H))) := by
          have hh : 1 ≤ Real.exp H * (Real.exp H * Real.exp H ^ n * Real.exp H) :=
            one_le_mul_of_one_le_of_one_le hE (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hE)) hE)
          refine le_trans (add_le_add hh (mul_le_mul (hc.trans hsmall)
            (mul_le_mul (mul_le_mul_of_nonneg_right (ha.trans (show R ≤ Real.exp H by linarith)) (by positivity))
              hb₁ hb' (by positivity)) (by positivity) (by positivity))) ?_
          change Real.exp H * (Real.exp H * Real.exp H ^ n * Real.exp H) +
            Real.exp H * (Real.exp H * Real.exp H ^ n * Real.exp H) ≤ _
          rw [← two_mul]
          conv_rhs => rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_right hn hH, show R*H = R^3 by unfold H; ring]
    refine le_trans (mul_le_mul (show (T:ℝ) ≤ Real.exp T by linarith [Real.add_one_le_exp (T:ℝ)])
      (pow_le_pow_left₀ (by positivity) hbase T) (by positivity) (by positivity)) (le_trans ?_ hcap)
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hT (show 0 ≤ R^3 by positivity),
      le_mul_of_one_le_right (show 0 ≤ m*R^41 by positivity) h₁]
  · refine le_trans (Real.exp_le_exp.mpr ?_) hcap
    exact mul_le_mul (by linarith) h₃ hH (by positivity)




theorem manyStreamNorm {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) (d : ℕ) (A : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let β := Fin ⌈X m ^ 3⌉₊
    let N := m^k
    let J := m*⌈R⌉₊^(k+65)
    let L := jetOrder m
    let H := R^2
    let z := (2:ℝ)^((m:ℝ)*R^(k+70))
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let T := L+(collapsedFull P (Fin k → β)).card*(m-1)
    ∀ {B b : ℝ}, 1 ≤ B → B ≤ (m:ℝ)^A → 0 ≤ b → b ≤ (m:ℝ)^A →
      0 ≤ H ∧ 1 ≤ z ∧ 0 < J ∧
      1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H ∧
      (d:ℝ)*(B*m) ≤ Real.exp H ∧ Real.exp ((J:ℝ)*H) ≤ z ∧
      (∀ f : ℕ, f ≤ (J^d*N^d)^Fintype.card (Fin k × β) →
        (f:ℝ)*(Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) *
          simplexLoss d J B^Fintype.card (Fin k × β)) ≤ z) ∧
      (T:ℝ)*(1+(Fintype.card (P ⊕ (Fin k → β)):ℝ)*
        (Fintype.card (↥(allSelections (Fin k) (β × Fin d)))*(Real.exp H)^Fintype.card (Fin k × β)*b))^T ≤ z ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ z → max z (x*((x*(z*z))*z)) ≤ (2:ℝ)^((m:ℝ)*R^(k+71)) := by
  let K := k + ⌈A⌉₊
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((2:ℝ)^(k+65))),target_passive_scale scale K (d+2) 1, target_rows_real scale hk,
    nodeSelectionScale scale (Fin d) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    scale.m_top.eventually (eventually_ge_atTop (max 1 d)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 10 (10/Real.log 2)))]
    with i hlarge hs hn ha hf hm hr
  intro m R β N J L H z P T B b hb hb' hb₀ hb₁
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (le_max_left _ _).trans hm
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans_le hm₁
  have hd : (d:ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hR : 10 ≤ R := (le_max_left _ _).trans hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hlog : 10 ≤ R * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp ((le_max_right _ _).trans hr)
  have ha' : (Fintype.card ↥(allSelections (Fin k) (β × Fin d)):ℝ) ≤ R := by
    simpa only [Real.rpow_one] using ha.1
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact h.trans (by simpa only [Real.rpow_one] using hf.1)
  have hc : (Fintype.card (P ⊕ (Fin k → β)):ℝ) ≤ 2*R := by
    rw [Fintype.card_sum,Nat.cast_add,two_mul]
    exact add_le_add ((Nat.cast_le.mpr
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans ha') hf'
  have hceil : 1 ≤ ⌈R⌉₊ := Nat.ceil_pos.mpr hR₀
  have hJ₀ : 0 < J := Nat.mul_pos (by exact_mod_cast hm₀) (pow_pos hceil _)
  have hJ : (J:ℝ) ≤ (m:ℝ)*R^(k+25)*R^41 := by
    unfold J
    rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ hm₀.le
    calc
      _ ≤ (2*R)^(k+65) := pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one hR₀.le]) _
      _ ≤ R*R^(k+65) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = _ := by rw [← pow_succ']
  have hT : (T:ℝ) ≤ (m:ℝ)*R^(k+25)*R^41 := by
    refine le_trans (b:=(m:ℝ)*R^41) ?_ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hm₀.le (one_le_pow₀ hR₁)) (by positivity))
    have h₁ : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hR₁)
    have h₂ : (L:ℝ) < (m:ℝ)*R^40+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ := mul_le_mul hf' (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
      (Nat.cast_nonneg _) hR₀.le
    have h₅ := mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁
      (by decide : (40:ℕ) ≠ 0)) hm₀.le
    simp only [T, collapsedFull,Finset.card_map,Finset.card_univ,Nat.cast_add,Nat.cast_mul]
    rw [pow_succ R 40,← mul_assoc]
    linarith only [h₁,h₂,h₃,h₅,mul_le_mul_of_nonneg_left hR (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  let J' := m*⌈R⌉₊^(K+65)
  have hj : (J:ℝ) ≤ J' := Nat.cast_le.mpr (Nat.mul_le_mul_left _ (pow_le_pow_right₀ hceil
    (show k+65 ≤ K+65 by unfold K; omega)))
  obtain ⟨hj',_,he,hN⟩ := hs
  change (J':ℝ)+↑(d+2:ℕ)+1+J' ≤ Real.exp H at hj'
  change 1+↑(d+2:ℕ)*(1*((↑(m^K:ℕ):ℝ)+↑(m^K:ℕ)*J')) ≤ Real.exp H at he
  change (↑(m^K:ℕ):ℝ) ≤ Real.exp H at hN
  push_cast at he hj' hN
  have hAB : (m:ℝ)^A ≤ (m:ℝ)^⌈A⌉₊ :=
    (Real.rpow_le_rpow_of_exponent_le hm₁ (Nat.le_ceil A)).trans_eq (Real.rpow_natCast _ _)
  have hKN : (N:ℝ) ≤ (m:ℝ)^K := by
    unfold N
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hm₁ (Nat.le_add_right _ _)
  have hKA : (m:ℝ)^A ≤ (m:ℝ)^K := hAB.trans (pow_le_pow_right₀ hm₁ (Nat.le_add_left _ _))
  have hBN : B*N ≤ (m:ℝ)^K := by
    unfold K N
    rw [Nat.cast_pow,pow_add,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb'.trans hAB) (by positivity)
  have hB₀ : 0 ≤ B := zero_le_one.trans hb
  have hB' : B ≤ (m:ℝ)^K := hb'.trans hKA
  have h₁ : (d:ℝ)*B+B+1 ≤ Real.exp H := by
    nlinarith [mul_le_mul_of_nonneg_left hB' (Nat.cast_nonneg (α:=ℝ) d),
      show 0 ≤ ((d:ℝ)+2)*((m:ℝ)^K*J') by positivity]
  have h₂ : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H := by
    refine le_trans (add_le_add le_rfl (mul_le_mul
      (by linarith : (d:ℝ) ≤ d+2) ?_ (by positivity) (by positivity))) he
    rw [one_mul,mul_add,← mul_assoc]
    exact add_le_add hBN (mul_le_mul hBN hj (by positivity) (by positivity))
  have h₃ : (d:ℝ)*(B*m) ≤ Real.exp H := by
    have hmn : (m:ℝ) ≤ (N:ℝ) := by
      unfold N
      rw [Nat.cast_pow]
      exact le_self_pow₀ hm₁ hk.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hmn.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (N:ℝ)*J))) hB₀)
      (Nat.cast_nonneg _)) ((le_add_of_nonneg_left zero_le_one).trans h₂)
  obtain ⟨cost,mask,hz⟩ := manyNormBudget (one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hR₁ (n:=k+25))) hR hlog (hd.trans (le_mul_of_one_le_right hm₀.le (one_le_pow₀ hR₁))) hn hJ hT hc ha' hb hb₀
    (by linarith) h₁ (hKN.trans hN) (hb₁.trans (hKA.trans hN))
  rw [mul_assoc (m:ℝ) (R^(k+25)) (R^45),← pow_add] at cost mask hz
  have hz₁ : 1 ≤ z := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨sq_nonneg _, hz₁, hJ₀, h₂, h₃, hz, cost, mask, ?_⟩
  intro x hx hx'
  have hz₀ : 0 ≤ z := zero_le_one.trans hz₁
  refine (max_le (le_self_pow₀ hz₁ (by decide : (5:ℕ) ≠ 0))
    ((show x*((x*(z*z))*z) ≤ z*((z*(z*z))*z) by gcongr).trans (by ring_nf; exact le_rfl))).trans ?_
  unfold z
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),pow_succ R (k+70),← mul_assoc]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (by norm_num; linarith) (by positivity))

#print axioms manyStreamNorm
end Q484.CompareFull




