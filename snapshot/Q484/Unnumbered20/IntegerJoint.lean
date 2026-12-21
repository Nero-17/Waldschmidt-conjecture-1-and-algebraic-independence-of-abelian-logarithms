import Q484.Unnumbered20.DiscEvalPlaces

namespace Q484.Unnumbered20
open NumberField MvPolynomial Q484.Local

theorem discIntegerJoint {F J : Type*} [Field F] [NumberField F] {n : ℕ}
    (P : J → MvPolynomial (Fin n) F) (S M : ℝ) (hS : 0 ≤ S) (hM : 1 ≤ M)
    (hd : ∀ j, ((P j).totalDegree : ℝ) ≤ S)
    (ha : ∀ (w : InfinitePlace F) j a, ‖w.embedding ((P j).coeff a)‖ ≤ Real.exp S)
    (hc : jointEnvelope (K := F) (fun y => ∃ j a, (P j).coeff a = y) S) :
    let d := ⌈S⌉₊
    let family := fun y : F => ∃ (z : Fin n → ℤ), (∀ i, |(z i : ℝ)| ≤ M) ∧
      ∃ j, eval (fun i => (z i : F)) (P j) = y
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ q, coefficientCost q f (fun _ => 0) ≤ S) ∧
      (∀ (v : FinitePlace F) y, family y → v y ≤ Real.exp (f v)) ∧
      (∀ (w : InfinitePlace F) y, family y →
        ‖w.embedding y‖ ≤ Real.exp (S + d * Real.log M + n * Real.log ((d : ℝ) + 1))) ∧
      jointEnvelope family (S + d * Real.log M + n * Real.log ((d : ℝ) + 1)) := by
  intro d family
  obtain ⟨f,a,hf,ha₀,cost,run⟩ := Q484.PositiveSection.zeroJetEval P d S
    (fun j => by exact_mod_cast (hd j).trans (Nat.le_ceil S)) hc
  have cf (q) : coefficientCost q f (fun _ => 0) ≤ S := by
    refine le_trans ?_ (cost q)
    unfold coefficientCost
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
    exact mul_le_mul_of_nonneg_left (ha₀ w) (by positivity)
  have vf (v : FinitePlace F) (y) (hy : family y) : v y ≤ Real.exp (f v) := by
    obtain ⟨z,_,j,rfl⟩ := hy
    have hi (i : Fin n) : v (z i : F) ≤ Real.exp 0 := by
      rw [Real.exp_zero]
      exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_intCast_le_one
        (by simp) (map_one v) (fun x => v.val.map_neg x)
    simpa only [zero_mul,add_zero] using (run (fun i => (z i : F))).2.1 v 0 le_rfl hi j
  let A := S + d * Real.log M + n * Real.log ((d : ℝ) + 1)
  have va (w : InfinitePlace F) (y) (hy : family y) : ‖w.embedding y‖ ≤ Real.exp A := by
    obtain ⟨z,hz,j,rfl⟩ := hy
    have h := discEvalArch w.embedding (P j) S M (fun i => (z i : ℂ)) (hd j) (ha w j) hM
      (fun i => by rw [Complex.norm_intCast]; simpa using hz i)
    rw [MvPolynomial.eval_eq, support_map_of_injective (P j) w.embedding.injective] at h
    rw [MvPolynomial.eval_eq]
    simpa only [map_sum, map_mul, map_prod, map_pow, map_intCast, coeff_map] using h
  let B := d * Real.log M + n * Real.log ((d : ℝ) + 1)
  refine ⟨f,hf,cf,vf,va,f,fun w => a w + B,hf,fun w => add_nonneg (ha₀ w) ?_,vf,?_,?_⟩
  · have hlog := Real.log_nonneg hM
    have hdlog := Real.log_nonneg (show 1 ≤ (d : ℝ) + 1 by simp)
    unfold B
    positivity
  · rintro w y ⟨z,hz,j,rfl⟩
    have h := (run (fun i => (z i : F))).2.2 w.embedding (Real.log M) (Real.log_nonneg hM)
      (fun i => by
        rw [map_intCast, Complex.norm_intCast, Real.exp_log (zero_lt_one.trans_le hM)]
        simpa using hz i) j
    simpa only [B, InfinitePlace.mk_embedding, Fintype.card_fin, Real.log_pow,
      mul_comm (Real.log M), add_assoc] using h
  · intro q
    have h := add_le_add_left (cost q) B
    simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul, ← add_assoc]
    have hq := cost q
    unfold coefficientCost at hq
    unfold B
    linarith

#print axioms discIntegerJoint
end Q484.Unnumbered20
