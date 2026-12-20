import Q484.Katz.Entry77TrimCosts
namespace Q484.HeightGrid
open Q484.Division Q484.Mixed Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4000000

theorem entry77_trim_union {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    {R : ℝ} (hr : 0 < R) {c : ℕ} {cost recv arch : ℝ}
    (a : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c cost recv arch)
    (except : ↥(primesOverFinset place (𝓞 F)) → S → Finset I)
    (budget : ∀ v u, ((except v u).card : ℝ) * R^62 + (Fintype.card I : ℝ) * c ≤
      (Fintype.card I : ℝ) * R^31) :
    ∃ (mask : ↥(primesOverFinset place (𝓞 F)) → S → Finset I) (deleted : ℕ),
      (∀ v u, except v u ⊆ mask v u) ∧
      (∀ v u, Fintype.card (JetIndex d J) * (mask v u).card ≤ deleted) ∧
      (deleted : ℝ)*R^31 ≤ Fintype.card (JetIndex d J × I) ∧
      ∀ v u y, y ∉ mask v u → ∀ j, (∑ t, j t) ≤ J →
        ‖algebraMap F (receiveField F q place v) (a u y j)‖ ≤ (2:ℝ)^recv := by
  obtain ⟨bad,hb,hraw⟩ := entry77_trim_costs q place hr.le a data
  refine ⟨fun v u => except v u ∪ bad v, ⌊(Fintype.card (JetIndex d J × I):ℝ)/R^31⌋₊,
    fun _ _ => Finset.subset_union_left,?_,?_,?_⟩
  · intro v u
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < R^31)).mpr
    have h : ((except v u ∪ bad v).card : ℝ) * R^31 ≤ Fintype.card I := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < R^31)
      rw [mul_assoc, ← pow_add]
      have hu : ((except v u ∪ bad v).card : ℝ) ≤ (except v u).card + ((bad v).card:ℝ) :=
        by exact_mod_cast Finset.card_union_le (except v u) (bad v)
      refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ R^62)).trans ?_
      rw [add_mul]
      exact (add_le_add le_rfl (hb v)).trans (budget v u)
    rw [Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact (le_div_iff₀ (by positivity : 0 < R^31)).mp (Nat.floor_le (by positivity))
  · intro v u y hy
    exact hraw v u y (fun h => hy (Finset.mem_union_right _ h))
#print axioms entry77_trim_union
end Q484.HeightGrid
