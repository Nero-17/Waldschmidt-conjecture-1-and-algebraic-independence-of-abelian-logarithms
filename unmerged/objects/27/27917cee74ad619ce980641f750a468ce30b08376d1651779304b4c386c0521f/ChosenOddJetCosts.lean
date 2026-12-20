import Q484.HeightFull.ChosenOddApproxJet
import Q484.MixedFull.JetRowCosts
import Q484.SignedFull.DirectTrimCost
namespace Q484.Mixed
open Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

variable {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

variable {R : ℝ} {c J : ℕ} {cost recv arch : ℝ}
theorem oddPolynomialJetCosts {V : Type} (fw : complexBallApproximation F) (hr : 2 ≤ R) (hc : (c:ℝ) ≤ R^64)
    (a : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (data : jetRowCosts q place J (fun u y k m => (a u y k).coeff m) R c cost recv arch) :
    let raw := fun u => productJet J (a u)
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      (∀ v i j, ‖algebraMap F (receiveField F q place v) (U i j)‖ ≤ (2:ℝ)^(R^192)) ∧
      jointEnvelope (fun z => ∃ i j k m, ((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m = z) (2*cost) ∧
      (∀ v i j k m, ‖algebraMap F (receiveField F q place v) (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤ (2:ℝ)^recv) ∧
      (∀ (τ : F →+* ℂ) i j k m, ‖τ (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤ (2:ℝ)^arch) := by
  intro raw
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,hrow,
    reg,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch⟩ := data
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 ≤ R := by linarith
  have hceil := Nat.ceil_le.mpr hp'
  obtain ⟨s,sub,card⟩ := Finset.exists_subset_cardinality_eq
    ((Nat.pow_le_pow_left hceil 2).trans hp)
  have hs' : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ← Finset.card_ne_zero, card]
    exact pow_ne_zero _ (Nat.ceil_pos.mpr (by positivity)).ne'
  have hn : (s.card:ℝ) ≤ R^64 := by
    rw [card,Nat.cast_pow]
    have hh₁ : 1 ≤ R^31 := one_le_pow₀ hr₁
    calc
      _ ≤ (R^31 * R)^2 := pow_le_pow_left₀ (by positivity)
        ((Nat.ceil_lt_add_one (show 0 ≤ R^31 by positivity)).le.trans
          (by nlinarith only [hh₁,mul_le_mul_of_nonneg_left hr (show 0 ≤ R^31 by positivity)])) _
      _ = _ := by ring
  have hsc : (s.card:ℝ) ≤ sample.card := by exact_mod_cast Finset.card_le_card sub
  have hfac : (s.card.factorial:ℝ)^c ≤ (sample.card.factorial:ℝ)^c := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le_factorial
      (Finset.card_le_card sub)) _
  have hpow := pow_le_pow_left₀ (show 0 ≤ (s.card:ℝ)+1 by positivity)
    (add_le_add_left hsc 1) c
  obtain ⟨U,rank,norm,env,fin,cplx⟩ := oddPolynomialJet (J:=J) q place recvHeight fw s hs'
    ⌈R^31⌉₊ B c card.ge R hr₀ (Nat.le_ceil _)
    bad bad' (fun l x => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hf l x))
    (fun l x => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (ha l x))
    H hh ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hsc hh)).trans hb)
    a hrow b aa reg reg' A Hbudget hA
    (le_trans (by gcongr) hcst) hb₀ haa hbudget hrate aMax hmax
  refine ⟨U,rank,fun v i j => (norm v i j).trans (Q484.HeightGrid.chosen_factorial_cost hr hn hc),
    env.mono (fun _ h => h) ?_,fun v i j k m => (fin v i j k m).trans
      (le_trans (max_le_max (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hfac (by positivity))) hrecv),
    fun τ i j k m => (cplx τ i j k m).trans (le_trans ?_ harch)⟩
  · have h0 : 0 ≤ Hbudget := by
      refine le_trans ?_ (hbudget ∅)
      unfold coefficientCost
      simp only [Finset.sum_empty,zero_add]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (haa v)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 1 ≤ (sample.card.factorial:ℝ)^c :=
      one_le_pow₀ (by exact_mod_cast Nat.factorial_pos sample.card)
    have hm := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hfac) hl.le
    have hn₀ := div_nonneg (Real.log_nonneg h1) hl.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    linarith only [hm,hn₀,h0,hA]
  · gcongr

#print axioms oddPolynomialJetCosts
end Q484.Mixed
