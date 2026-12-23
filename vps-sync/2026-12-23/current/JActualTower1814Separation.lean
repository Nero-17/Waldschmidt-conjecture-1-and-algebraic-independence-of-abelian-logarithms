import JActualTower1647LogRows
namespace Q484.Curve

theorem tower1814Separation {L E V J : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module L E] [AddCommGroup V] [Module L V]
    (B : J → Type*) (a : J → ℕ)
    (forward : E →ₗ[L] V) (back : V →ₗ[L] E)
    (n : ℕ) (hn : 0 < n) (comp : ∀ y, back (forward y) = n • y)
    (coord : V ≃ₗ[L] (∀ j, B j → Fin (a j) → L)) :
    ∃ R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L),
      (∀ y j b, R j b y = coord (forward y) j b) ∧
      ∀ y z : E, (∀ j b, R j b y = R j b z) → y = z := by
  let T := coord.toLinearMap.comp forward
  let R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L) :=
    fun j b => (LinearMap.proj b).comp ((LinearMap.proj j).comp T)
  refine ⟨R, fun _ _ _ => rfl, ?_⟩
  intro y z h
  have he : forward y = forward z := by
    apply coord.injective
    funext j b
    exact h j b
  have hc := congrArg back he
  rw [comp, comp, ← Nat.cast_smul_eq_nsmul L, ← Nat.cast_smul_eq_nsmul L] at hc
  have hn' : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
  have h' := congrArg (fun u : E => (n : L)⁻¹ • u) hc
  simpa only [inv_smul_smul₀ hn'] using h'

#print axioms tower1814Separation
end Q484.Curve
