import JZShiftPF

namespace Q484.Main
open Finset NumberField Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

noncomputable def shiftPlaceAb (S : Finset (FinitePlace K)) :
    InfinitePlace K ⊕ ↥S → K →*₀ ℝ :=
  Sum.elim (fun v => MonoidWithZeroHom.ofClass v)
    (fun v => MonoidWithZeroHom.ofClass v.val)

noncomputable def shiftPlaceWeight (S : Finset (FinitePlace K)) :
    InfinitePlace K ⊕ ↥S → ℝ :=
  Sum.elim (fun v => (v.mult : ℝ) / finrank ℚ K)
    (fun _ => 1 / (finrank ℚ K : ℝ))

theorem shift_number_pf (S : Finset (FinitePlace K)) (x : K) (hx : x ≠ 0)
    (hs : ∀ v : FinitePlace K, v ∉ S → v x = 1) :
    ∑ w, shiftPlaceWeight S w * Real.log (shiftPlaceAb S w x) = 0 := by
  have hf : (∏ᶠ v : FinitePlace K, v x) = ∏ v ∈ S, v x := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    exact Classical.byContradiction fun hn => hv (hs v hn)
  have hp := NumberField.prod_abs_eq_one hx
  rw [hf] at hp
  have hi (v : InfinitePlace K) (_ : v ∈ univ) : v x ^ v.mult ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero v).mpr hx)
  have hv (v : FinitePlace K) (_ : v ∈ S) : v x ≠ 0 := (map_ne_zero v).mpr hx
  have hl := congrArg Real.log hp
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr hi) (Finset.prod_ne_zero_iff.mpr hv),
    Real.log_prod hi, Real.log_prod hv, Real.log_one] at hl
  simp only [Real.log_pow] at hl
  rw [Fintype.sum_sum_type]
  change (∑ v : InfinitePlace K, ((v.mult : ℝ) / finrank ℚ K) * Real.log (v x)) +
    (∑ v ∈ S.attach, (1 / (finrank ℚ K : ℝ)) * Real.log (v.val x)) = 0
  have aux (a b : ℝ) : (a / finrank ℚ K) * b = a * b / finrank ℚ K := by ring
  simp only [aux, one_mul, ← Finset.sum_div]
  rw [Finset.sum_attach S (fun v => Real.log (v x)), ← add_div, hl, zero_div]

theorem shift_number_det_height {Row n : Type} [Fintype n] [DecidableEq n]
    (L g : ℕ) (M : (Fin L → Row) → Finset (Fin L) → Matrix n n K)
    (s : Fin L → Row)
    (hn : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1), (M s t).det ≠ 0)
    (S : Finset (FinitePlace K))
    (hs : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      ∀ v : FinitePlace K, v ∉ S → v (M s t).det = 1)
    (C : ℝ) (hC : 0 ≤ C)
    (each : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      (∑ w, shiftPlaceWeight S w * max 0 (Real.log (shiftPlaceAb S w (M s t).det))) ≤ C) :
    (∑ w, shiftPlaceWeight S w * max 0 (Real.log (shiftPlaceAb S w
      (∏ t : ↥((univ : Finset (Fin L)).powersetCard (g+1)), (M s t.val).det⁻¹)))) ≤
      (L.choose (g+1) : ℝ) * C ∧
    (L.choose (g+1) : ℝ) * C ≤ (L : ℝ) ^ (g+1) * C := by
  refine shift_inverse_den_height L g (fun r t => (M r t).det) s hn
    (shiftPlaceAb S) (shiftPlaceWeight S) ?_ C hC ?_ each
  · intro w
    cases w with
    | inl v => exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    | inr v => exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · intro t ht
    exact shift_number_pf S (M s t).det (hn t ht) (hs t ht)

theorem shift_number_common_support {T : Type} (tests : Finset T) (d : T → K)
    (hd : ∀ t ∈ tests, d t ≠ 0) :
    ∃ S : Finset (FinitePlace K), ∀ t ∈ tests, ∀ v : FinitePlace K, v ∉ S → v (d t) = 1 := by
  have harch (x : K) (hx : x ≠ 0)
      (hinf : ¬ (Function.mulSupport (fun v : FinitePlace K => v x)).Finite) :
      (∏ v : InfinitePlace K, v x ^ v.mult) = 1 := by
    have hp := NumberField.prod_abs_eq_one hx
    rw [finprod_of_infinite_mulSupport hinf, mul_one] at hp
    exact hp
  have htwo : (∏ v : InfinitePlace K, v ((2 : ℕ) : K) ^ v.mult) ≠ 1 := by
    simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
    exact (one_lt_pow₀ (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ))
      (Module.finrank_pos (R := ℚ) (M := K)).ne').ne'
  have htwo0 : ((2 : ℕ) : K) ≠ 0 := by norm_num
  have htwoFin : (Function.mulSupport (fun v : FinitePlace K => v ((2 : ℕ) : K))).Finite :=
    Classical.byContradiction fun h => htwo (harch _ htwo0 h)
  have hfin (t : ↥tests) : (Function.mulSupport (fun v : FinitePlace K => v (d t.val))).Finite := by
    by_contra hinf
    have hx := harch _ (hd t.val t.property) hinf
    have hmul : (Function.mulSupport
        (fun v : FinitePlace K => v (((2 : ℕ) : K) * d t.val))).Finite := by
      by_contra h
      have hp := harch _ (mul_ne_zero htwo0 (hd t.val t.property)) h
      simp only [map_mul, mul_pow, Finset.prod_mul_distrib, hx, mul_one] at hp
      exact htwo hp
    apply hinf
    apply (htwoFin.union hmul).subset
    intro v hv
    by_cases h : v ((2 : ℕ) : K) = 1
    · right
      change v (((2 : ℕ) : K) * d t.val) ≠ 1
      rw [map_mul, h, one_mul]
      exact hv
    · exact Or.inl h
  refine ⟨univ.biUnion (fun t : ↥tests => (hfin t).toFinset), ?_⟩
  intro t ht v hv
  by_contra hne
  exact hv (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, mem_univ _,
    (Set.Finite.mem_toFinset (hfin ⟨t, ht⟩)).mpr hne⟩)

end Q484.Main
