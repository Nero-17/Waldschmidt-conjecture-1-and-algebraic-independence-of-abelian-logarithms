import Q484.HeightGrid.NodesCost
namespace Q484.HeightGrid
open NumberField MvPolynomial
open scoped NumberField

theorem n17SharedSubstitutionPower {F S I : Type} [Field F] [NumberField F]
    (a : ℤ) (N b cut degree jet : ℕ) (hN : 0 < N) (hb : 0 < b)
    (P : I → Fin (cut + degree + jet + 1) → MvPolynomial S F)
    (orig : ∀ i j, clearsGrid b (P i j)) :
    let D := cut + degree + jet
    let d := b * N^D
    let Q := fun i => ∑ j : Fin (D+1), C (((a : F) / (N : F)) ^ j.val) * P i j
    0 < d ∧ ∀ i, clearsGrid d (Q i) ∧
      ∃ B : MvPolynomial S (𝓞 F), ∀ (L : Type) [Field L] (σ : F →+* L),
        C (d : L) * MvPolynomial.map σ (Q i) =
          MvPolynomial.map σ (MvPolynomial.map (algebraMap (𝓞 F) F) B) := by
  classical
  intro D d Q
  refine ⟨Nat.mul_pos hb (pow_pos hN D),?_⟩
  intro i
  choose B hB using fun j => orig i j
  let R : MvPolynomial S (𝓞 F) :=
    ∑ j : Fin (D+1), C ((a : 𝓞 F)^j.val * (N : 𝓞 F)^(D-j.val)) * B j
  have clear : C (d : F) * Q i = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    unfold R Q
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hscalar : (d : F) * (((a : F) / (N : F)) ^ j.val) =
        ((a : F)^j.val * (N : F)^(D-j.val)) * (b : F) := by
      have hn : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
      have hp : (N : F)^D = (N : F)^(D-j.val) * (N : F)^j.val := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
      unfold d
      rw [Nat.cast_mul, Nat.cast_pow, hp, div_pow]
      field_simp
    rw [map_mul, MvPolynomial.map_C, ← hB j, ← mul_assoc, ← map_mul, hscalar,
      map_mul, mul_assoc]
    simp only [map_mul, map_pow, map_natCast, map_intCast]
  refine ⟨⟨R,clear⟩,R,?_⟩
  intro L _ σ
  rw [← clear, map_mul, MvPolynomial.map_C, map_natCast σ d]

#print axioms n17SharedSubstitutionPower
end Q484.HeightGrid
