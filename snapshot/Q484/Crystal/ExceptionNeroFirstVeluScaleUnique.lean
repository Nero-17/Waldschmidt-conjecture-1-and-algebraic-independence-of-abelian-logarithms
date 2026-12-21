import Q484.Crystal.ExceptionNeroFirstVeluBaseExplicit

namespace Q484.Crystal.NeroFirstCopy

theorem firstVeluScaleUnique {H : Type*} [AddCommGroup H]
    (ey : ℂ →+ H) (Λ : ℤ × ℤ →+ ℂ)
    (ker : ∀ z, ey z = 0 ↔ ∃ v, Λ v = z)
    {a b : ℂ} (agree : ∀ z : ℂ, ey (a*z) = ey (b*z)) : a = b := by
  by_contra h
  have inj : Function.Injective (fun x : ℝ => (a-b)*(x : ℂ)) := by
    intro x y e
    exact Complex.ofReal_injective (mul_left_cancel₀ (sub_ne_zero.mpr h) e)
  apply Set.not_countable_univ (α := ℝ)
  apply ((Set.countable_range Λ).preimage inj).mono
  intro x _
  apply (ker ((a-b)*(x : ℂ))).mp
  rw [sub_mul,map_sub,agree,sub_self]

theorem firstVeluScaleMarkedUnique {F H V : Type*} [Field F]
    [AddCommGroup H] [AddCommGroup V] (σ : F →+* ℂ)
    (ey : ℂ →+ H) (Λ : ℤ × ℤ →+ ℂ)
    (ker : ∀ z, ey z = 0 ↔ ∃ v, Λ v = z)
    (ty : V ≃+ H) (image : ℂ → V) (a b : F)
    (u : ∀ z, image z = ty.symm (ey (σ a*z)))
    (v : ∀ z, image z = ty.symm (ey (σ b*z))) : a = b := by
  apply σ.injective
  apply firstVeluScaleUnique ey Λ ker
  intro z
  exact ty.symm.injective ((u z).symm.trans (v z))

theorem firstVeluScaleLatticeUnique (Λ Λ' : ℤ × ℤ →+ ℂ)
    (inj : Function.Injective Λ) (R : ℤ × ℤ → ℤ × ℤ) {a b : ℂ}
    (u : ∀ v, a * Λ v = Λ' (R v)) (v : ∀ w, b * Λ w = Λ' (R w)) : a = b := by
  have hn : Λ (1,0) ≠ 0 := by
    intro h
    have he := inj (h.trans (map_zero Λ).symm)
    exact one_ne_zero (congrArg Prod.fst he : (1 : ℤ) = 0)
  exact mul_right_cancel₀ hn ((u (1,0)).trans (v (1,0)).symm)

#print axioms firstVeluScaleUnique
#print axioms firstVeluScaleMarkedUnique
#print axioms firstVeluScaleLatticeUnique
end Q484.Crystal.NeroFirstCopy
