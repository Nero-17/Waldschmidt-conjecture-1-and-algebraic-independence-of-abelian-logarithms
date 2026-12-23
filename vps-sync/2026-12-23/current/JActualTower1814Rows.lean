import JActualTower1728Regular
namespace Q484.Curve

theorem tower1814Rows {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    (basis : Module.Basis I F V) (B : J → Type*) (a : J → ℕ)
    (pick : ∀ j, B j → Fin (a j) ↪ I) :
    ∃ rows : ∀ j, B j → (Fin (a j) → F) →ₗ[F] V,
      (∀ j b, Function.Injective (rows j b)) ∧
      ∀ j b k, rows j b (Pi.single k 1) = basis (pick j b k) := by
  classical
  let rows : ∀ j, B j → (Fin (a j) → F) →ₗ[F] V := fun j b =>
    { toFun := fun w => ∑ k, w k • basis (pick j b k)
      map_add' := by
        intro u v
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨rows, ?_, ?_⟩
  · intro j b
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have h := basis.linearIndependent.comp (pick j b) (pick j b).injective
    funext k
    exact Fintype.linearIndependent_iff.mp h w hw k
  · intro j b k
    change ∑ l, (Pi.single k (1 : F) : Fin (a j) → F) l • basis (pick j b l) = _
    simp [Pi.single_apply]

#print axioms tower1814Rows
end Q484.Curve
