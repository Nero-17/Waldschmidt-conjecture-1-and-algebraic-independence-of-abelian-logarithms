import Q484.SignedFull.DirectFinalJetWordMass
import Q484.SignedFull.DirectPsiRowM
namespace Q484.CompareFull.Split
open Q484.Scales Q484.Signed.Direct Q484.HeightGrid Q484.Smooth Q484.Mixed
open Q484.PositiveSection Q484.Readout MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 1500000

theorem chosenTowerCut {I ρ : Type} [Fintype I] [Fintype ρ] (z : I → ℚ)
    (b a₀ : ℕ) (ha : b+8 ≤ a₀) (Ccut : ℝ) :
    ∀ᶠ m : ℕ in atTop, let R := smoothR m
    ∀ (P : ℝ), (m:ℝ) ≤ P →
    ∀ {F S : Type} [Field F] [CharZero F] (letter : S → MvPolynomial ρ F)
      (D : ℕ) (G : ℝ), (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G ≤ (m:ℝ)*R^(b+7) →
      (∀ u, (letter u).totalDegree ≤ D) →
      (∀ (ψ : F →+* ℂ) u j, ‖ψ ((letter u).coeff j)‖ ≤ Real.exp G) →
      1 ≤ Ccut →
      (⌈Ccut*P⌉₊:ℝ) ≤ P*R^a₀ ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (algebraMap ℚ F (z i))‖ ≤ (m:ℝ)^5) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) u, ((letter u).totalDegree:ℝ) ≤ P*R^a₀ ∧
       simplexMass (MvPolynomial.map σ.toRingHom (letter u)) ≤ Real.exp (P*R^a₀)) := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => ‖algebraMap ℚ ℂ (z i)‖)).bddAbove
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈B⌉₊,
    smooth_top.eventually (eventually_ge_atTop (Ccut+1)),
    smooth_top.eventually (eventually_ge_atTop ((Fintype.card ρ:ℝ)+1))] with m hm hb hr hc
  intro R P hP F S _ _ letter D G hd hg hdeg hcoeff hcut
  change Ccut+1 ≤ R at hr
  change (Fintype.card ρ:ℝ)+1 ≤ R at hc
  have hr1 : 1 ≤ R := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := hm1.trans hP
  have hp0 : 0 ≤ P := by linarith
  have hpow : (m:ℝ)*R^(b+7)*R ≤ P*R^a₀ := by
    rw [mul_assoc,← pow_succ]
    exact mul_le_mul hP (pow_le_pow_right₀ hr1 ha) (by positivity) hp0
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ P*R := by
        nlinarith only [Nat.ceil_lt_add_one (show 0 ≤ Ccut*P by positivity),hp,
          mul_le_mul_of_nonneg_left hr hp0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by omega : a₀ ≠ 0)) hp0
  · intro σ i
    rw [σ.commutes]
    exact (hB (Set.mem_range_self i)).trans ((Nat.le_ceil B).trans
      ((Nat.cast_le.mpr hb).trans (le_self_pow₀ hm1 (by decide : 5 ≠ 0))))
  · intro σ u
    refine ⟨(Nat.cast_le.mpr (hdeg u)).trans (hd.trans
      ((le_mul_of_one_le_right (by positivity) hr1).trans hpow)),?_⟩
    have hh := finalJetCoeffMass σ (letter u) (hdeg u) (hcoeff σ.toRingHom u)
    rw [gridNodeSimplex] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (D:ℝ)) (Fintype.card ρ))
      (Real.exp_pos G).le).trans ?_)
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    refine le_trans ?_ hpow
    nlinarith only [hg,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (Fintype.card ρ)),
      mul_le_mul_of_nonneg_left hc (show 0 ≤ (m:ℝ)*R^(b+7) by positivity)]

#print axioms chosenTowerCut
end Q484.CompareFull.Split
