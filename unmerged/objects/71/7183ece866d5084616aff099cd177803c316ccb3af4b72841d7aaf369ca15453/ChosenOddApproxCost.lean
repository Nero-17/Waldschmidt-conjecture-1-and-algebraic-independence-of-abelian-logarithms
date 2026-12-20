import Q484.HeightFull.ChosenOddApproxFinite
import Q484.Local.NumberFieldHeight
import Q484.Local.CorrectedEnvelope
import Q484.Local.WaveSupport

namespace Q484.Local

open NumberField Module

/-- JointHeight specialized to Mathlib's number-field normalization.
The finite place values already include local degrees. -/
theorem odd_number_field_joint_height (ℓ : ℕ) (hℓ : 0 < ℓ) {K : Type*} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (B t c : ℕ)
    (h2 : ∀ v : FinitePlace K, v ∉ s → v ((ℓ : K)^B) = 1)
    (hf : ∀ v : FinitePlace K, v ∉ s → v ((t.factorial : K) ^ c) = 1)
    (b y : FinitePlace K → ℝ) (a z : InfinitePlace K → ℝ)
    (X Y A : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ v ∈ s, 0 ≤ b v) (ha' : ∀ v, 0 ≤ a v)
    (hfin : ∀ v ∈ s, y v ≤ max (v ((ℓ : K)^B))⁻¹
      ((2 : ℝ) ^ b v * (v ((t.factorial : K) ^ c))⁻¹))
    (hinf : ∀ v, z v ≤ (2 : ℝ) ^ a v + c * (X * ((2 : ℝ) ^ a v * Y + 1))) :
    (∑ v ∈ s, Real.log (max 1 (y v)) / finrank ℚ K) +
      (∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * Real.log (max 1 (z v))) ≤
      ((B:ℝ)*Real.log ℓ / Real.log 2 + (∑ v ∈ s, b v / finrank ℚ K) + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 +
        (∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * a v) + A) * Real.log 2 := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcost := finite_integer_binary_cost (K := K) (ℓ ^ B) (by positivity) s (by simpa using h2)
  have hfact := finite_integer_binary_cost (K := K) (t.factorial ^ c)
    (pow_ne_zero _ (Nat.factorial_ne_zero _)) s (by simpa using hf)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hcost hfact
  rw [Real.log_pow] at hcost
  have vp (v : FinitePlace K) (x : K) (h : x ≠ 0) : 0 < v x := by
    exact lt_of_le_of_ne (NonnegHomClass.apply_nonneg v x) (Ne.symm ((map_ne_zero v).mpr h))
  have hunit (v : FinitePlace K) (n : ℕ) (hn : n ≠ 0) :
      0 ≤ -Real.log (v (n : K)) / Real.log 2 := by
    apply div_nonneg _ ht.le
    apply neg_nonneg.mpr
    apply Real.log_nonpos (by exact (vp v (n : K) (by exact_mod_cast hn)).le)
    exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one (by simp) (map_one v)
  have hlog {r u : ℝ} (hu : 0 ≤ u) (hr : r ≤ (2 : ℝ) ^ u) :
      Real.log (max 1 r) ≤ u * Real.log 2 := by
    have h := max_le (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hu) hr
    simpa only [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] using
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 r)) h
  have hf' : (∑ v ∈ s, Real.log (max 1 (y v)) / finrank ℚ K) ≤
      ((B:ℝ)*Real.log ℓ / Real.log 2 + (∑ v ∈ s, b v / finrank ℚ K) + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2) * Real.log 2 := by
    rw [← hcost, ← hfact, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← add_div, ← add_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hd := hunit v (ℓ ^ B) (by positivity)
    have hg := hunit v (t.factorial ^ c) (pow_ne_zero _ (Nat.factorial_ne_zero _))
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hd hg
    have h := hb v hv
    refine hlog (by linarith) ((hfin v hv).trans ?_)
    rw [inverse_binary_cost (vp v ((ℓ : K)^B) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne'))),
      inverse_binary_cost (vp v ((t.factorial : K) ^ c) (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero t))),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact max_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hi : (∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * Real.log (max 1 (z v))) ≤
      ((∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * a v) + A) * Real.log 2 := by
    calc
      _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * ((a v + A) * Real.log 2) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply hlog (add_nonneg (ha' v) ha)
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact arch_joint_height_entry (ha' v) hx hc (hinf v)
      _ = _ := by
        simp only [← mul_assoc, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib,
          infinite_weight_normalized, one_mul]
  linarith

end Q484.Local





namespace Q484.Local
open NumberField Module MvPolynomial

/-- The family index may include both frequencies and receiving places.
Only the corrected coefficient matrices need simultaneous local bounds. -/
theorem odd_corrected_family_envelope (ℓ : ℕ) (hℓ : 0 < ℓ) {K V I T : Type*} [Field K] [NumberField K] [Fintype I]
    (raw : V → Matrix I I (MvPolynomial T K)) (U : V → Matrix I I K)
    (B t c : ℕ) (b : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ)
    (X Y A H : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ s, coefficientCost s b a ≤ H)
    (hfin : ∀ (w : FinitePlace K) v i j (d : T →₀ ℕ),
      w ((((raw v).map (fun p => p.coeff d)) * U v : Matrix I I K) i j) ≤
        max (w ((ℓ : K)^B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : K) ^ c))⁻¹))
    (hinf : ∀ (w : InfinitePlace K) v i j (d : T →₀ ℕ),
      ‖w.embedding ((((raw v).map (fun p => p.coeff d)) * U v : Matrix I I K) i j)‖ ≤
        (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))) :
    jointEnvelope (K := K) (fun z => ∃ v i j d,
      ((raw v * (U v).map C : Matrix I I (MvPolynomial T K)) i j).coeff d = z)
      (((B:ℝ)*Real.log ℓ / Real.log 2 + H + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) := by
  classical
  let y := fun w : FinitePlace K =>
    max (w ((ℓ : K)^B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : K) ^ c))⁻¹)
  let z := fun w : InfinitePlace K =>
    (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))
  have he (v : V) (i j : I) (d : T →₀ ℕ) :
      ((raw v * (U v).map C : Matrix I I (MvPolynomial T K)) i j).coeff d =
      (((raw v).map (fun p => p.coeff d) * U v : Matrix I I K) i j) := by
    have hm (q : MvPolynomial T K) (u : K) : (q * C u).coeff d = q.coeff d * u := by
      rw [mul_comm, coeff_C_mul, mul_comm]
    simp only [Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum, hm]
  refine ⟨fun w => Real.log (max 1 (y w)), fun w => Real.log (max 1 (z w)),
    fun w => Real.log_nonneg (le_max_left _ _), fun w => Real.log_nonneg (le_max_left _ _),
    ?_, ?_, ?_⟩
  · rintro w _ ⟨v,i,j,d,rfl⟩
    rw [he, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact (hfin w v i j d).trans (le_max_right _ _)
  · rintro w _ ⟨v,i,j,d,rfl⟩
    rw [he, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact (hinf w v i j d).trans (le_max_right _ _)
  · intro s
    have h2 : (Function.mulSupport (fun w : FinitePlace K => w ((ℓ : K)^B))).Finite :=
      FinitePlace.hasFiniteMulSupport (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne'))
    have hf : (Function.mulSupport (fun w : FinitePlace K => w ((t.factorial : K) ^ c))).Finite :=
      FinitePlace.hasFiniteMulSupport (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero t))
    let S := s ∪ (h2.toFinset ∪ hf.toFinset)
    have hs2 (w : FinitePlace K) (hw : w ∉ S) : w ((ℓ : K)^B) = 1 := by
      by_contra hn
      exact hw (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (h2.mem_toFinset.mpr hn)))))
    have hsf (w : FinitePlace K) (hw : w ∉ S) : w ((t.factorial : K) ^ c) = 1 := by
      by_contra hn
      exact hw (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (hf.mem_toFinset.mpr hn)))))
    have h := odd_number_field_joint_height ℓ hℓ S B t c hs2 hsf b y a z X Y A hx ha hc
      (fun w _ => hb w) ha' (fun _ _ => le_rfl) (fun _ => le_rfl)
    unfold coefficientCost
    refine le_trans (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (show s ⊆ S from Finset.subset_union_left)
      (fun w _ _ => div_nonneg (Real.log_nonneg (le_max_left 1 (y w))) (by positivity)))
      le_rfl) (h.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hB := hbudget S
    unfold coefficientCost at hB
    linarith

end Q484.Local


namespace Q484.Local
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

variable {F V D S : Type} [Field F] [NumberField F] [Fintype S] [Fintype D]
  {t : ℕ}

theorem odd_waveSupport (ℓ : ℕ) (hℓ : 0 < ℓ) (raw : S → Matrix (Fin t × D) (Fin t × D) (MvPolynomial V F))
    (B c : ℕ) (b : FinitePlace F → ℝ) (hb : ∀ l, 0 ≤ b l)
    (bad : FinitePlace F → Finset (Fin t)) (hc : ∀ l, (bad l).card ≤ c)
    (reg : ∀ (l : FinitePlace F) u d i, i ∉ bad l → ∀ k r,
      l ((raw u (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l) :
    ∃ (s : Finset (FinitePlace F)) (bad' : FinitePlace F → Finset (Fin t)),
      (∀ l, (bad' l).card ≤ c) ∧
      (∀ l, l ∉ s → bad' l = ∅) ∧
      (∀ (l : FinitePlace F), l ∉ s → l ((ℓ : F)^B) = 1) ∧
      (∀ l, l ∉ s → waveMf raw l = 1) ∧
      (∀ (l : FinitePlace F) u d i, i ∉ bad' l → ∀ k r,
        l ((raw u (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l) := by
  classical
  have hm := rowMf_finite (waveSamples raw)
  have ht := FinitePlace.hasFiniteMulSupport (show (ℓ : F)^B ≠ 0 from pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne'))
  let s := hm.toFinset ∪ ht.toFinset
  have one (l : FinitePlace F) (hl : l ∉ s) : waveMf raw l = 1 := by
    by_contra h
    exact hl (Finset.mem_union_left _ (hm.mem_toFinset.mpr h))
  refine ⟨s, fun l => if l ∈ s then bad l else ∅, ?_, ?_, ?_, one, ?_⟩
  · intro l
    change (if l ∈ s then bad l else ∅).card ≤ c
    split
    · exact hc l
    · simp
  · intro l hl
    exact if_neg hl
  · intro l hl
    by_contra h
    exact hl (Finset.mem_union_right _ (ht.mem_toFinset.mpr h))
  · intro l u d i hi k r
    by_cases hl : l ∈ s
    · simp only [hl, ↓reduceIte] at hi
      exact reg l u d i hi k r
    · refine (wave_full_f raw l u d i k r).trans ?_
      rw [one l hl]
      exact Real.one_le_rpow (by norm_num) (hb l)


end Q484.Local

