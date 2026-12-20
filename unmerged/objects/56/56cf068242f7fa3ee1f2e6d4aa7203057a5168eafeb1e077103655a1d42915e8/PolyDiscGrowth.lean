import Q484.MixedFull.PolyGridMeasured
import Q484.Scales.CoordinateSize
namespace Q484.QuantTheta
open Q484.Mixed Q484.PositiveSection Q484.Scales Q484.Smooth Q484.Local Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem discCard (l k : ℕ) : Fintype.card (↥(discIndices l k)) ≤ (k+1)^l := by
  let f : ↥(discIndices l k) → JetIndex l (k+1) := fun x =>
    ⟨x.val, Nat.lt_succ_of_le ((mem_discIndices _ _ _).mp x.property)⟩
  exact (Fintype.card_le_of_injective f (by
    intro x y h
    exact Subtype.ext (congrArg (fun z : JetIndex l (k+1) => z.val) h))).trans (coordinate_jet_bound _ _)

theorem polyLogPow {X S : ℝ} (hx : 1 ≤ X) (hs : 1 ≤ S) (hl : Real.log X ≤ S^2)
    {k : ℕ} (hk : (k:ℝ) ≤ X) {x : ℝ} (h : 1 ≤ x) (hu : x ≤ X) :
    Real.log (x^k) ≤ X*S^2 := by
  rw [Real.log_pow]
  exact mul_le_mul hk ((Real.log_le_log (zero_lt_one.trans_le h) hu).trans hl)
    (Real.log_nonneg h) (zero_le_one.trans hx)

theorem polyLogCard {X S : ℝ} (hx : 1 ≤ X) (hs : 1 ≤ S) (hl : Real.log X ≤ S^2)
    {k c t : ℕ} (hk : (k:ℝ) ≤ X) (ht : (t:ℝ)+1 ≤ X) (hc : c ≤ (t+1)^k) :
    Real.log ((c:ℝ)+1) ≤ 2*(X*S^2) := by
  have h : (c:ℝ) ≤ ((t:ℝ)+1)^k := by exact_mod_cast hc
  have hu : 1 ≤ (t:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hv := one_le_pow₀ hu (n:=k)
  refine (Real.log_le_log (by positivity) (show (c:ℝ)+1 ≤ 2*((t:ℝ)+1)^k by linarith)).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith only [polyLogPow hx hs hl hk hu ht,one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hs (n:=2)),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem wordBound (I : Type) [Fintype I] (l J d b : ℕ) (H G X R : ℝ)
    (hr : 1 ≤ R) (hx : 1 ≤ X) (hlog : Real.log X ≤ R^2)
    (hj : (J:ℝ) ≤ X) (hd : ((d+J*b:ℕ):ℝ)+1 ≤ X)
    (hh : 0 ≤ H) (hh' : H ≤ 2*X) (hg : 0 ≤ G) (hg' : G ≤ R)
    (hc : (Fintype.card I:ℝ) ≤ X)
    (hl : Real.log ((l:ℝ)+1) ≤ R)
    (ha : Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) ≤ R) :
    0 ≤ zeroWordHeight I l J d b H G ∧
    zeroWordHeight I l J d b H G + H ≤ 10 * (X*R^2) ∧
    0 ≤ Real.log ((((d+J*b:ℕ):ℝ)+1)^Fintype.card I) ∧
    Real.log ((((d+J*b:ℕ):ℝ)+1)^Fintype.card I) ≤ X*R^2 := by
  have hx0 := zero_lt_one.trans_le hx
  have hr2 : R ≤ R^2 := by nlinarith
  have x2 : X ≤ X*R^2 := le_mul_of_one_le_right hx0.le (hr.trans hr2)
  have hJ : 1 ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos J
  have hf : Real.log (J.factorial:ℝ) ≤ X*R^2 := by
    have h : (J.factorial:ℝ) ≤ X^J :=
      (show (J.factorial:ℝ) ≤ (J:ℝ)^J by exact_mod_cast Nat.factorial_le_pow J).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hj J)
    have h' := Real.log_le_log (zero_lt_one.trans_le hJ) h
    rw [Real.log_pow] at h'
    exact h'.trans (mul_le_mul hj hlog (Real.log_nonneg hx) hx0.le)
  have hl' : Real.log (((l:ℝ)+1)^J) ≤ X*R^2 := by
    rw [Real.log_pow]
    exact mul_le_mul hj (hl.trans hr2) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) hx0.le
  have hp : 1 ≤ ((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hpoly (u : ℕ) (hu : (u:ℝ)+1 ≤ X) :
      Real.log (((u:ℝ)+1)^Fintype.card I) ≤ X*R^2 := by
    rw [Real.log_pow]
    exact mul_le_mul hc ((Real.log_le_log (by positivity) hu).trans hlog)
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) hx0.le
  have hd' := hpoly d ((add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right d (J*b))) _).trans hd)

  have hmain : (J:ℝ) * (G + Real.log ((((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) *
      (((d+J*b:ℕ):ℝ)+1))) ≤ 3*(X*R^2) := by
    rw [Real.log_mul (zero_lt_one.trans_le hp).ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left (show G + (Real.log (((Fintype.card I:ℝ)+1)*((b:ℝ)+1)^Fintype.card I) + Real.log (((d+J*b:ℕ):ℝ)+1)) ≤ 3*R^2 by
      linarith only [hg',ha,(Real.log_le_log (by positivity) hd).trans hlog,hr2])
      (Nat.cast_nonneg J)).trans ?_
    exact (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3*R^2)).trans (by apply le_of_eq; ring)
  refine ⟨?_,?_,Real.log_nonneg (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))),hpoly _ hd⟩
  · unfold zeroWordHeight
    exact add_nonneg (add_nonneg (add_nonneg
      (add_nonneg hh (Real.log_nonneg (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))))
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hg
        (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hp (le_add_of_nonneg_left (Nat.cast_nonneg _)))))))
      (Real.log_nonneg hJ)) (Real.log_nonneg (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  · unfold zeroWordHeight
    linarith only [hh',x2,hd',hmain,hf,hl']





theorem polyDiscGrowth (ρ : Type) [Fintype ρ] (dim l A J d b : ℕ) (H G X S : ℝ)
    (hs : 1 ≤ S) (hx : 1 ≤ X) (hl : Real.log X ≤ S^2)
    (hd : ((A+J+(d+(A+J)*b):ℕ):ℝ)+1 ≤ X)
    (hh : 0 ≤ H) (hh' : H ≤ 2*X) (hg : 0 ≤ G) (hg' : G ≤ S)
    (hc : (Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)):ℝ) ≤ X)
    (hl' : Real.log ((l:ℝ)+1) ≤ S)
    (ha : Real.log (((Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)):ℝ)+1)*
      ((b:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))) ≤ S)
    (hn : 2*(dim:ℝ)+3 ≤ X) (hk : (l:ℝ) ≤ X) :
    zeroDiscHeight ρ dim l A J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G) ≤ 20*(X*S^2) := by
  have hK : ((A+J:ℕ):ℝ)+1 ≤ X := by push_cast at hd ⊢; linarith [Nat.cast_nonneg (α:=ℝ) d, mul_nonneg (by positivity : 0 ≤ (A:ℝ)+J) (Nat.cast_nonneg (α:=ℝ) b)]
  have hD : ((d+(A+J)*b:ℕ):ℝ)+1 ≤ X := by push_cast at hd ⊢; linarith
  have hA : (A:ℝ)+1 ≤ X := by push_cast at hK; linarith
  have hK' : ((A+J:ℕ):ℝ) ≤ X := by linarith
  have hw := (wordBound _ l (A+J) d b H G X S hs hx hl hK' hD hh hh' hg hg' hc hl' ha).2.1
  have h₁ := polyLogPow hx hs hl hK' (by linarith : 1 ≤ 2*(dim:ℝ)+3) hn
  have h₂ := polyLogCard hx hs hl hk hK (discCard l (A+J))
  have h₃ := polyLogCard hx hs hl (by linarith : (dim:ℝ) ≤ X) hA (discCard dim A)
  have h₄ := polyLogPow hx hs hl hc (le_add_of_nonneg_left (Nat.cast_nonneg _)) hK
  have pair (x y : ℕ) : Real.log ((x:ℝ)*y+1) ≤ Real.log ((x:ℝ)+1) + Real.log ((y:ℝ)+1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith
  unfold zeroDiscHeight
  rw [Real.log_mul (by positivity) (by positivity), Fintype.card_prod, Nat.cast_mul]
  linarith only [hw,hh,h₁,h₂,h₃,h₄,pair (Fintype.card (↥(discIndices l (A+J)))) (Fintype.card (↥(discIndices dim A))),show 0 ≤ X*S^2 by positivity]
end Q484.QuantTheta


