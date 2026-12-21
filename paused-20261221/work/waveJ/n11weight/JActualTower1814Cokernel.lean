import JActualTower1802Isogeny
namespace Q484.Curve

theorem tower1814Cokernel {P H : Type*} [AddCommGroup P] [AddCommGroup H]
    (embed : P →+ H) (back : H →+ P) (n : ℕ) (hn : 0 < n)
    (comp : ∀ x, embed (back x) = n • x)
    {m : ℕ} (generators : (Fin m → ℤ) →+ H) (onto : Function.Surjective generators) :
    Finite (H ⧸ embed.range) := by
  let q := QuotientAddGroup.mk' embed.range
  let f : (Fin m → Fin n) → H ⧸ embed.range :=
    fun a => q (generators (fun i => ((a i).val : ℤ)))
  apply Finite.of_surjective f
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective embed.range x
  obtain ⟨z,rfl⟩ := onto y
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let a : Fin m → Fin n := fun i => ⟨(z i % (n : ℤ)).toNat, by
    have h₁ := Int.emod_nonneg (z i) hn'.ne'
    have h₂ := Int.emod_lt_of_pos (z i) hn'
    omega⟩
  let b : Fin m → ℤ := fun i => z i / (n : ℤ)
  have he : (fun i => ((a i).val : ℤ)) + n • b = z := by
    funext i
    change ((z i % (n : ℤ)).toNat : ℤ) + n • (z i / (n : ℤ)) = z i
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne'), nsmul_eq_mul]
    exact Int.emod_add_mul_ediv _ _
  have hz : q (n • generators b) = 0 := by
    rw [← comp]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  refine ⟨a, ?_⟩
  change q (generators (fun i => ((a i).val : ℤ))) = q (generators z)
  conv_rhs => rw [← he, map_add, map_nsmul, map_add, hz, add_zero]

#print axioms tower1814Cokernel
end Q484.Curve
