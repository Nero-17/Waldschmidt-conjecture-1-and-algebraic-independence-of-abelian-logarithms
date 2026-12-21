import Q484.Unnumbered.AppBLoadedNetworkN8

namespace Q484.Unnumbered.PinsActualN7
open Filter
open scoped Classical

theorem eventualProgramFitsN8 {ι : Type} {l : Filter ι} {h : ι → ℕ}
    (hh : Tendsto h l atTop) (code : List Bool) :
    ∀ᶠ i in l, code.length ≤ (h i)^2 := by
  filter_upwards [hh.eventually (eventually_ge_atTop code.length)] with i hi
  change code.length ≤ h i at hi
  apply hi.trans
  cases h i with
  | zero => simp
  | succ n => rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)

theorem eventualLoadedN8 {ι : Type} {l : Filter ι} {h : ι → ℕ}
    (hh : Tendsto h l atTop) (code : List Bool) :
    ∀ᶠ i in l, ∀ (D : PinsActualN7) (k m d : ℕ)
      (rows : ∀ v, ControllerRows ((h i)^2) (D.Legal v))
      [states : ∀ v, Fintype (rows v).State]
      (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
        (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)
      (_fits : Fintype.card D.V + 1 ≤ 2^k) (hk : k ≤ m),
      ∃ encode : Option D.V → Fin k → Bool, Function.Injective encode ∧
        ∃ w : Fin ((h i)^2) → Bool, w = controllerPadN6 code ∧
          (∀ v : D.V, ∀ q : D.Legal v,
            ∃! z : SelectorN7 m × (rows v).SettingN7,
              decodeCanonicalN7 (fixedSelectorN7 hk ∘ encode) z.1 = some (some v) ∧
              (rows v).acceptsN7 w z.2 ∧ z.2.1 = q) ∧
          (∑ s, selectorWeightN7 (decodeCanonicalN7 (fixedSelectorN7 hk ∘ encode))
            ((D.plan rows network).finiteOutputN7 w) s) =
            1 + ∑ v : D.V, (2 : ℝ) ^ D.weight v •
              ∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 w a},
                network v a.val.2.2.2.1 a.val.2.2.2.2 := by
  filter_upwards [eventualProgramFitsN8 hh code] with i hc
  intro D k m d rows states network fits hk
  obtain ⟨encode, hi, load⟩ := D.loadedNetworkN8 (h := h i) rows network fits hk
  exact ⟨encode, hi, load code hc⟩

#print axioms eventualLoadedN8
end Q484.Unnumbered.PinsActualN7
