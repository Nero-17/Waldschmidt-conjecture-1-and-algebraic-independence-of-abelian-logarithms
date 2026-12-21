import Q484.Local.MaximalDen
namespace Q484.TraceFull
open NumberField Q484.Local
open scoped NumberField Classical

theorem pack1431_dyadic {F I : Type} [Field F] [NumberField F] [Fintype I]
    (x : I → F) (d : I → ℕ) (z : I → ℤ)
    (hx : ∀ i, x i = (z i : F) / 2 ^ d i) :
    let D := Finset.univ.sup d
    (2 : 𝓞 F) ^ D ∈ maximalDen x ∧ maximalDen x ≠ ⊥ ∧
    ∀ (t : ℕ) (J : Type) [Fintype J] (n : J → ℕ), (∀ j, n j ≤ t) →
      ∀ (p : ∀ j, Fin (n j) → I) (w : J → ℤ),
      ∃ b : ℤ, ((2 : F) ^ D) ^ t *
        (∑ j, (w j : F) * ∏ k, x (p j k)) = (b : F) := by
  intro D
  let num := fun i => z i * 2 ^ (D - d i)
  have hnum (i : I) : (2 : F) ^ D * x i = (num i : F) := by
    have hd : d i ≤ D := Finset.le_sup (f := d) (Finset.mem_univ i)
    rw [hx, ← mul_div_assoc]
    apply (div_eq_iff (pow_ne_zero (d i) (by norm_num : (2 : F) ≠ 0))).2
    dsimp only [num]
    push_cast
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd, mul_comm]
  have hmem : (2 : 𝓞 F) ^ D ∈ maximalDen x := by
    intro i
    refine ⟨(num i : 𝓞 F), ?_⟩
    simpa only [map_pow, map_ofNat, map_intCast] using hnum i
  refine ⟨hmem, ?_, ?_⟩
  · intro he
    rw [he, Ideal.mem_bot] at hmem
    exact (pow_ne_zero D (by norm_num : (2 : 𝓞 F) ≠ 0)) hmem
  · intro t J inst n hn p w
    refine ⟨∑ j, w j * ((2 : ℤ) ^ D) ^ (t - n j) * ∏ k, num (p j k), ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul, Int.cast_mul, Int.cast_prod]
    simp_rw [← hnum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    have ht : ((2 : F) ^ D) ^ t =
        ((2 : F) ^ D) ^ (t - n j) * ((2 : F) ^ D) ^ n j := by
      rw [← pow_add, Nat.sub_add_cancel (hn j)]
    rw [ht]
    ring
end Q484.TraceFull
