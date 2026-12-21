import JActualTowerNextTrace
namespace Q484.Curve
open Module Function

theorem towerNextTraceCoordinates {G S U L D : Type*}
    [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G]
    [AddCommGroup S] [Module (ZMod 2) S] [FiniteDimensional (ZMod 2) S]
    [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup L] [Module (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
    [AddCommGroup D] [Module (ZMod 2) D] [FiniteDimensional (ZMod 2) D]
    (norm : S →ₗ[ZMod 2] U) (htotal : finrank (ZMod 2) S ≤ 4)
    (u v : S) (hu : norm u ≠ 0) (hv : norm v ≠ 0) (huv : norm u ≠ norm v)
    (points : D →ₗ[ZMod 2] G) (first second : G →ₗ[ZMod 2] LinearMap.ker norm)
    (atTwo : G →ₗ[ZMod 2] L) (loc : LinearMap.ker norm →ₗ[ZMod 2] U)
    (fstLocal sndLocal : L →ₗ[ZMod 2] U)
    (hd : finrank (ZMod 2) D = 2)
    (hind : Injective (loc.comp (first.comp points)))
    (third : G →ₗ[ZMod 2] LinearMap.ker norm)
    (inj : Injective (first.prod (second.prod third)))
    (relation : ∀ x, first x + second x + third x = 0)
    (hf : ∀ x, fstLocal (atTwo x) = loc (first x))
    (hs : ∀ x, sndLocal (atTwo x) = loc (second x))
    (dim : finrank (ZMod 2) L = 4) (T : L →ₗ[ZMod 2] L)
    (trace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (action : U →ₗ[ZMod 2] U) (equiv : ∀ x, fstLocal (T x) = action (fstLocal x)) :
    finrank (ZMod 2) G = 2 := by
  let rational : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] S :=
    (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight u +
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight v
  have detect : ∀ x, norm (rational x) = 0 → x = 0 := by
    rintro ⟨a,b⟩ h
    change norm (a • u + b • v) = 0 at h
    rw [map_add, map_smul, map_smul] at h
    have binary : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl
    · rfl
    · exact (hv (by simpa using h)).elim
    · exact (hu (by simpa using h)).elim
    · have hsum : norm u + norm v = 0 := by simpa using h
      have hdouble : norm v + norm v = 0 := by
        have hz : (1 : ZMod 2) + 1 = 0 := by decide
        simpa only [add_smul, one_smul, zero_smul] using
          congrArg (fun c : ZMod 2 => c • norm v) hz
      exact (huv (add_right_cancel (hsum.trans hdouble.symm))).elim
  refine towerNextTraceRank norm htotal rational detect points first second atTwo loc
    fstLocal sndLocal hd hind ?_ hf hs dim T trace action equiv
  intro x h₁ h₂
  have h₃ : third x = 0 := by simpa only [h₁, h₂, zero_add] using relation x
  apply inj
  rw [map_zero]
  change (first x, second x, third x) = (0, 0, 0)
  rw [h₁, h₂, h₃]

#print axioms towerNextTraceCoordinates
end Q484.Curve
