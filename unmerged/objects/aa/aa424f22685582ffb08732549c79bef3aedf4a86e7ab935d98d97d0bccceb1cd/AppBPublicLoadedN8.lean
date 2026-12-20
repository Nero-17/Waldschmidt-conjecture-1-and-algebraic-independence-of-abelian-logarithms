import Q484.Unnumbered.AppBTraceEquivN8
import Q484.Unnumbered.AppBProgramLoadN8

namespace Q484.Unnumbered.PinsActualN7
open scoped Classical

/-- Allocate one public word for every setting and one for the identity branch.
The codebook is fixed before the padded program and all old labels. -/
theorem publicLoadedN8 (D : PinsActualN7) {h k m : ℕ}
    (rows : ∀ v, ControllerRows (h^2) (D.Legal v))
    (fits : Fintype.card D.V + 1 ≤ 2^k) (hk : k ≤ m) :
    ∃ encode : Option D.V → Fin k → Bool, Function.Injective encode ∧
      ∀ code : List Bool, code.length ≤ h^2 →
        ∃ w : Fin (h^2) → Bool,
          (controllerReadN7 code.length (controllerCopyN6 w (h^2)) = code ∧
            ∀ i : Fin (h^2), code.length ≤ i.val → controllerCopyN6 w (h^2) i = false) ∧
          ∀ v : D.V, ∀ q : D.Legal v,
            ∃! z : SelectorN7 m × (rows v).SettingN7,
              decodeCanonicalN7 (fixedSelectorN7 hk ∘ encode) z.1 = some (some v) ∧
              (rows v).acceptsN7 w z.2 ∧ z.2.1 = q := by
  have hcard : Fintype.card (Option D.V) ≤ Fintype.card (Fin k → Bool) := by
    simpa using fits
  let encode := fun v : Option D.V =>
    (Fintype.equivFin (Fin k → Bool)).symm
      (Fin.castLE hcard (Fintype.equivFin (Option D.V) v))
  have hi : Function.Injective encode := by
    intro v v' hv
    apply (Fintype.equivFin (Option D.V)).injective
    apply Fin.ext
    exact congrArg (fun j : Fin (Fintype.card (Fin k → Bool)) => j.val) ((Fintype.equivFin (Fin k → Bool)).symm.injective hv)
  refine ⟨encode,hi,?_⟩
  intro code bound
  obtain ⟨w,hw,_⟩ := controllerSelfProgramN8 h code bound
  exact ⟨w,hw,D.publicTraceN8 rows w hk encode hi⟩

#print axioms publicLoadedN8
end Q484.Unnumbered.PinsActualN7
