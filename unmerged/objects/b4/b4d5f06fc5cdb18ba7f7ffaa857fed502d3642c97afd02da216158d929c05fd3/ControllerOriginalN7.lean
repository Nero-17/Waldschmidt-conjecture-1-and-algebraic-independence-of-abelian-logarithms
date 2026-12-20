import Q484.Unnumbered.AppBPinsActualN7
import Q484.Unnumbered.ControllerConfigurationN7
import Q484.Unnumbered.ControllerPadReadN7
namespace Q484.Unnumbered
open scoped Classical
namespace PinsActualN7
variable (D : PinsActualN7) {n d : ℕ}
  (rows : ∀ v, ControllerRows n (D.Legal v))
  (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
    (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)

theorem configurationTotalN7 [states : ∀ v, Fintype (rows v).State] (code : List Bool) :
    @ControllerPlan.configurationSumN7 n d (D.plan rows network) states
      (controllerCopyN6 (controllerPadN6 code) n) =
      1 + (D.pairs rows network).rawPairSumN7 := by
  rw [controllerCopyN6_done]
  exact @ControllerPlan.configuration_eqN7 n d (D.plan rows network) states (D.pairs rows network) _
end PinsActualN7

namespace ControllerRows
variable {n : ℕ} {Pair : Type} (c : ControllerRows n Pair)
theorem acceptedInitialN7 (code : List Bool) (fits : code.length ≤ n)
    (a : c.SettingN7)
    (ha : c.acceptsN7 (controllerCopyN6 (controllerPadN6 code) n) a) :
    a.2.1 = controllerPadN6 code ∧
    controllerReadN7 code.length a.2.1 = code ∧
    a.2.2.1 0 = c.init (controllerPadN6 code) a.1 ∧
    ∃! t : c.FiniteRowsN7 (controllerPadN6 code),
      c.settingOfN7 (controllerPadN6 code) t = a := by
  have hr := c.acceptedPadReadN7 code fits a ha
  rw [controllerCopyN6_done] at ha
  exact ⟨funext ha.1, hr.1, hr.2.2 0, (c.acceptsN7_iff _ a).mp ha⟩

theorem rejectedInitialN7 {M : Type} [AddCommMonoid M]
    (code : List Bool) (fits : code.length ≤ n)
    (weight : c.SettingN7 → M) (a : c.SettingN7)
    (bad : controllerReadN7 code.length a.2.1 ≠ code ∨
      a.2.2.1 0 ≠ c.init (controllerPadN6 code) a.1 ∨
      ∃ i : Fin n, code.length ≤ i.val ∧ a.2.1 i ≠ false) :
    c.acceptedWeightN7 (controllerCopyN6 (controllerPadN6 code) n)
      weight a = 0 := by
  apply c.rejectedN7
  intro ha
  obtain ⟨_,hr,h0,_⟩ := c.acceptedInitialN7 code fits a ha
  rcases bad with h | h | ⟨i,hi,h⟩
  · exact h hr
  · exact h h0
  · exact h ((c.acceptedPadReadN7 code fits a ha).2.1 i hi)
end ControllerRows
#print axioms ControllerRows.rejectedInitialN7
#print axioms PinsActualN7.configurationTotalN7
end Q484.Unnumbered

