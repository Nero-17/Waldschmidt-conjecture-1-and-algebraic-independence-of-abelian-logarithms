import Q484.Unnumbered.AppBPublicLoadedN8
import Q484.Unnumbered.AppBTraceNetworkN8

namespace Q484.Unnumbered.PinsActualN7
open scoped Classical

theorem loadedNetworkN8 (D : PinsActualN7) {h k m d : ℕ}
    (rows : ∀ v, ControllerRows (h^2) (D.Legal v))
    [∀ v, Fintype (rows v).State]
    (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
      (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)
    (fits : Fintype.card D.V + 1 ≤ 2^k) (hk : k ≤ m) :
    ∃ encode : Option D.V → Fin k → Bool, Function.Injective encode ∧
      ∀ code : List Bool, code.length ≤ h^2 →
        ∃ w : Fin (h^2) → Bool, w = controllerPadN6 code ∧
          (∀ v : D.V, ∀ q : D.Legal v,
            ∃! z : SelectorN7 m × (rows v).SettingN7,
              decodeCanonicalN7 (fixedSelectorN7 hk ∘ encode) z.1 = some (some v) ∧
              (rows v).acceptsN7 w z.2 ∧ z.2.1 = q) ∧
          (∑ s, selectorWeightN7 (decodeCanonicalN7 (fixedSelectorN7 hk ∘ encode))
            ((D.plan rows network).finiteOutputN7 w) s) =
            1 + ∑ v : D.V, (2 : ℝ) ^ D.weight v •
              ∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 w a},
                network v a.val.2.2.2.1 a.val.2.2.2.2 := by
  obtain ⟨encode, hi, load⟩ := D.publicLoadedN8 rows fits hk
  refine ⟨encode, hi, ?_⟩
  intro code hc
  obtain ⟨w, hw, unique⟩ := load code hc
  refine ⟨w, (controllerProgramLoadN8 code hc w).mp hw, unique, ?_⟩
  rw [D.actualTraceNetworkRawN8 rows network w, ← D.total rows network w]
  apply selectorSumN7
  intro t
  have hh := (fixedSelectorN7_injective hk).comp hi
  exact ⟨_, (decodeCanonical_iffN7 _ hh _ t).mpr rfl,
    fun b hb => ((decodeCanonical_iffN7 _ hh b t).mp hb).symm⟩

#print axioms loadedNetworkN8
end Q484.Unnumbered.PinsActualN7
