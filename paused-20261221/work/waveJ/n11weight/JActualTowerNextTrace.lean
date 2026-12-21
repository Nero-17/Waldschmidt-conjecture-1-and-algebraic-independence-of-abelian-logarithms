import Q484.Curve.TraceRank
namespace Q484.Curve
open Module Function

theorem towerNextTraceRank {G S U L D : Type*}
    [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G]
    [AddCommGroup S] [Module (ZMod 2) S] [FiniteDimensional (ZMod 2) S]
    [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup L] [Module (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
    [AddCommGroup D] [Module (ZMod 2) D] [FiniteDimensional (ZMod 2) D]
    (norm : S →ₗ[ZMod 2] U) (htotal : finrank (ZMod 2) S ≤ 4)
    (rational : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] S)
    (detect : ∀ x, norm (rational x) = 0 → x = 0)
    (points : D →ₗ[ZMod 2] G) (first second : G →ₗ[ZMod 2] LinearMap.ker norm)
    (atTwo : G →ₗ[ZMod 2] L) (loc : LinearMap.ker norm →ₗ[ZMod 2] U)
    (fstLocal sndLocal : L →ₗ[ZMod 2] U)
    (hd : finrank (ZMod 2) D = 2)
    (hind : Injective (loc.comp (first.comp points)))
    (kummer : ∀ x, first x = 0 → second x = 0 → x = 0)
    (hf : ∀ x, fstLocal (atTwo x) = loc (first x))
    (hs : ∀ x, sndLocal (atTwo x) = loc (second x))
    (dim : finrank (ZMod 2) L = 4) (T : L →ₗ[ZMod 2] L)
    (trace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (action : U →ₗ[ZMod 2] U) (equiv : ∀ x, fstLocal (T x) = action (fstLocal x)) :
    finrank (ZMod 2) G = 2 := by
  have hinj : Injective (norm.rangeRestrict.comp rational) := by
    intro x y h
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub, map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  have hr : 2 ≤ finrank (ZMod 2) (LinearMap.range norm) := by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj
  have hp : Injective (first.prod second) := by
    intro x y h
    apply sub_eq_zero.mp
    apply kummer
    · rw [map_sub, sub_eq_zero]
      exact congrArg Prod.fst h
    · rw [map_sub, sub_eq_zero]
      exact congrArg Prod.snd h
  exact traceRankTwo norm htotal hr points first second atTwo loc fstLocal sndLocal
    hd hind hp hf hs dim T trace action equiv

#print axioms towerNextTraceRank
end Q484.Curve
