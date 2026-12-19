import Q484.Unnumbered.AppBPriceTailN6

namespace Q484.Unnumbered
open scoped Classical

/-- Keep the original labels even when several admissible paths prescribe identical pins. -/
noncomputable def appBWindowN7 {n : ℕ} {P : Type*} (E : ℕ)
    (j : Fin n → ℤ) (paths : Fin n → Finset P) (sign : Fin n → P → ℤ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => -(30*(E : ℤ)) ≤ j i ∧ j i < 20*(E : ℤ)),
    ∑ p ∈ paths i, (2 : ℝ)^(j i) * sign i p

/-- The compression lemma charges one modular remainder to the entire exterior sum. -/
theorem appBTotalTailN7 {E n : ℕ} {X err W : ℝ} {P : Type*}
    (j : Fin n → ℤ) (paths : Fin n → Finset P) (sign : Fin n → P → ℤ)
    (unit : ∀ i, ∀ p ∈ paths i, |sign i p| ≤ 1)
    (count : ((∑ i, (paths i).card : ℕ) : ℝ) ≤ (2 : ℝ)^(X + err))
    (total : ∃ a : ℤ, |(∑ i, ∑ p ∈ paths i, (2 : ℝ)^(j i) * sign i p) -
      W - (2 : ℝ)^(20*E) * a| ≤ (2 : ℝ)^(-(20*(E : ℤ)))) :
    CompressedPathsN6 E X err (appBWindowN7 E j paths sign) W := by
  let c (i : Fin n) : ℤ := ∑ p ∈ paths i, sign i p
  have group (i : Fin n) :
      (∑ p ∈ paths i, (2 : ℝ)^(j i) * sign i p) = (2 : ℝ)^(j i) * c i := by
    unfold c
    rw [← Finset.mul_sum, Int.cast_sum]
  refine ⟨n, j, c, fun i => (paths i).card, ?_, count, ?_, ?_⟩
  · intro i
    have h : |c i| ≤ ((paths i).card : ℤ) := by
      unfold c
      calc
        _ ≤ ∑ p ∈ paths i, |sign i p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ paths i, (1 : ℤ) := Finset.sum_le_sum (unit i)
        _ = _ := by simp
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · unfold appBWindowN7
    simp_rw [group]
    rw [Finset.sum_filter]
  · obtain ⟨a, ha⟩ := total
    refine ⟨a, ?_⟩
    simp_rw [group] at ha
    rw [show 20*(E : ℤ) = ((20*E : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast] at ha
    rw [one_div]
    exact ha

theorem appBTotalEntryN7 {E n : ℕ} {X err W : ℝ} {P : Type*}
    (j : Fin n → ℤ) (paths : Fin n → Finset P) (sign : Fin n → P → ℤ)
    (hE : 0 < E) (price : X + err ≤ 9*(E : ℝ))
    (unit : ∀ i, ∀ p ∈ paths i, |sign i p| ≤ 1)
    (count : ((∑ i, (paths i).card : ℕ) : ℝ) ≤ (2 : ℝ)^(X + err))
    (total : ∃ a : ℤ, |(∑ i, ∑ p ∈ paths i, (2 : ℝ)^(j i) * sign i p) -
      W - (2 : ℝ)^(20*E) * a| ≤ (2 : ℝ)^(-(20*(E : ℤ)))) :
    CompressedEntryN6 E (appBWindowN7 E j paths sign) W ∧
      ∃ a : ℤ, |appBWindowN7 E j paths sign - W - (2 : ℝ)^(20*E) * a| ≤
        1/(2 : ℝ)^(19*E) := by
  suffices entry : CompressedEntryN6 E (appBWindowN7 E j paths sign) W from
    ⟨entry, compressed_entryN6 entry⟩
  obtain ⟨m, k, c, sizes, hs, hc, keep, remainder⟩ :=
    appBTotalTailN7 j paths sign unit count total
  refine ⟨hE, m, k, c, ?_, keep, remainder⟩
  have bound : (2 : ℝ)^(X + err) ≤ (2 : ℝ)^(9*E) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact price
  refine le_trans ?_ (hc.trans bound)
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : |c i| ≤ (sizes i : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs i
  exact_mod_cast h

#print axioms appBTotalEntryN7
end Q484.Unnumbered
