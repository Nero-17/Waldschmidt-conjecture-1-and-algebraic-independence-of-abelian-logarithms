import Q484.HeightFull.ChosenLayerBound
namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical
variable {d : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K]
variable {P : PowerSeries (MvPowerSeries (Fin d) K)}
    {k : Fin d →₀ ℕ} {A B D : ℝ}
set_option maxHeartbeats 1600000

theorem chosenLayerC (x : K) (hx : ‖x‖ ≤ D) (hb : 0 ≤ B) :
    ChosenLayerBound k D B (PowerSeries.C (MvPowerSeries.C x)) := by
  intro l _ h
  have hd := (norm_nonneg _).trans hx
  rw [PowerSeries.coeff_C]
  split
  · rw [MvPowerSeries.coeff_C]
    split
    · subst l; simpa using hx
    · rw [norm_zero]; positivity
  · rw [map_zero,norm_zero]; positivity

theorem ChosenLayerBound.pow (hp : ChosenLayerBound k A B P) (ha : 0 ≤ A) (hb : 0 ≤ B) (m : ℕ) :
    ChosenLayerBound k (A^m) B (P^m) := by
  induction m with
  | zero => simpa using chosenLayerC (k:=k) (1:K) (le_of_eq (norm_one : ‖(1:K)‖ = 1)) hb
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hp (by positivity) ha hb

theorem chosenLayerEval {F V R : Type} [Field F] [CommRing R]
    (φ : R →+* MvPowerSeries (Fin d) K) (σ : F →+* K) (ι : F →+* R)
    (W : V → PowerSeries R) (p : MvPolynomial V F)
    (hφ : ∀ a, φ (ι a) = MvPowerSeries.C (σ a))
    (hW : ∀ i, ChosenLayerBound k A B (PowerSeries.map φ (W i)))
    (ha : 1 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (m : ℕ) (hm : p.totalDegree ≤ m)
    (hc : ∀ t, ‖σ (p.coeff t)‖ ≤ D) :
    ChosenLayerBound k (D*A^m) B (PowerSeries.map φ (eval₂Hom (PowerSeries.C.comp ι) W p)) := by
  classical
  have ha0 := zero_le_one.trans ha
  have prod (t : V →₀ ℕ) (s : Finset V) :
      ChosenLayerBound k (A^(∑ i ∈ s,t i)) B (∏ i ∈ s, (PowerSeries.map φ (W i))^(t i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using chosenLayerC (k:=k) (1:K) (le_of_eq (norm_one : ‖(1:K)‖ = 1)) hb
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
      exact ((hW i).pow ha0 hb _).mul ih (by positivity) (by positivity) hb
  intro l hl h
  conv_lhs => arg 1; arg 1; arg 1; arg 1; arg 1; rw [p.as_sum]
  simp only [map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t ht
  rw [eval₂Hom_monomial,RingHom.comp_apply,map_mul,PowerSeries.map_C,hφ,Finsupp.prod,map_prod]
  simp only [map_pow]
  refine ((chosenLayerC _ (hc t) hb).mul (prod t t.support) hd (by positivity) hb l hl h).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ha ((le_totalDegree ht).trans hm)) hd) (by positivity)

#print axioms chosenLayerEval
end Q484.HeightGrid
