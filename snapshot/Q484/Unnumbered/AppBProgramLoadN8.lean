import Q484.Unnumbered.ControllerOriginalN7

namespace Q484.Unnumbered

theorem controllerProgramLoadN8 {n : ℕ} (code : List Bool) (fits : code.length ≤ n)
    (w : Fin n → Bool) :
    (controllerReadN7 code.length (controllerCopyN6 w n) = code ∧
      ∀ i : Fin n, code.length ≤ i.val → controllerCopyN6 w n i = false) ↔
    w = controllerPadN6 code := by
  rw [controllerCopyN6_done]
  constructor
  · rintro ⟨read, tail⟩
    funext i
    by_cases hi : i.val < code.length
    · have e := congrArg (fun b : List Bool => b[i.val]?.getD false) read
      have hl : i.val < (controllerReadN7 code.length w).length := by
        simpa [controllerReadN7] using hi
      change (controllerReadN7 code.length w)[i.val]?.getD false =
        code[i.val]?.getD false at e
      rw [List.getElem?_eq_getElem hl] at e
      simpa [controllerReadN7, controllerPadN6, i.isLt] using e
    · exact (tail i (le_of_not_gt hi)).trans
        (controllerPadZeroN7 code i (le_of_not_gt hi)).symm
  · rintro rfl
    exact ⟨controllerPadPrefixN7 code fits, controllerPadZeroN7 code⟩

theorem controllerSelfProgramN8 (h : ℕ) (code : List Bool) (fits : code.length ≤ h ^ 2) :
    ∃! w : Fin (h ^ 2) → Bool,
      controllerReadN7 code.length (controllerCopyN6 w (h ^ 2)) = code ∧
      ∀ i : Fin (h ^ 2), code.length ≤ i.val → controllerCopyN6 w (h ^ 2) i = false := by
  exact ⟨controllerPadN6 code, (controllerProgramLoadN8 code fits _).mpr rfl,
    fun w hw => (controllerProgramLoadN8 code fits w).mp hw⟩

theorem ControllerRows.loadedInitialN8 {n : ℕ} {Pair : Type} (c : ControllerRows n Pair)
    (code : List Bool) (fits : code.length ≤ n) (w : Fin n → Bool)
    (read : controllerReadN7 code.length (controllerCopyN6 w n) = code)
    (tail : ∀ i : Fin n, code.length ≤ i.val → controllerCopyN6 w n i = false)
    (a : c.SettingN7) (ha : c.acceptsN7 (controllerCopyN6 w n) a) :
    a.2.1 = w ∧ controllerReadN7 code.length a.2.1 = code ∧
    a.2.2.1 0 = c.init w a.1 ∧
    ∃! t : c.FiniteRowsN7 w, c.settingOfN7 w t = a := by
  have hw := (controllerProgramLoadN8 code fits w).mp ⟨read, tail⟩
  subst w
  exact c.acceptedInitialN7 code fits a ha

#print axioms controllerSelfProgramN8
#print axioms ControllerRows.loadedInitialN8
end Q484.Unnumbered
