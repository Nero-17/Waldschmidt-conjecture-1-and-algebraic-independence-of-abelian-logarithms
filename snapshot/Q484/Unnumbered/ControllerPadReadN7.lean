import Q484.Unnumbered.ControllerAcceptedN7
import Q484.Unnumbered.AppBMachineN6

namespace Q484.Unnumbered
variable {n : ℕ}

def controllerReadN7 (k : ℕ) (u : Fin n → Bool) : List Bool :=
  List.ofFn (fun i : Fin k => if hi : i.val < n then u ⟨i.val,hi⟩ else false)

theorem controllerPadPrefixN7 (code : List Bool) (fits : code.length ≤ n) :
    controllerReadN7 code.length (controllerPadN6 (n := n) code) = code := by
  apply List.ext_getElem
  · simp [controllerReadN7]
  · intro i _ hi
    have hin : i < n := lt_of_lt_of_le hi fits
    simp [controllerReadN7,controllerPadN6,hin,List.getElem?_eq_getElem hi]

theorem controllerPadZeroN7 (code : List Bool) (i : Fin n) (hi : code.length ≤ i.val) :
    controllerPadN6 code i = false := by
  simp [controllerPadN6,List.getElem?_eq_none hi]

theorem controllerPadInjectiveN7 (k : ℕ) (fits : k ≤ n) :
    Function.Injective (fun code : {w : List Bool // w.length = k} =>
      controllerPadN6 (n := n) code.val) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  apply Subtype.ext
  change x = y
  change controllerPadN6 (n := n) x = controllerPadN6 (n := n) y at h
  have ex := controllerPadPrefixN7 x (hx.le.trans fits)
  have ey := controllerPadPrefixN7 y (hy.le.trans fits)
  rw [hx,h] at ex
  rw [hy] at ey
  exact ex.symm.trans ey

theorem ControllerRows.acceptedPadReadN7 {Pair : Type} (c : ControllerRows n Pair)
    (code : List Bool) (fits : code.length ≤ n) (a : c.SettingN7)
    (ha : c.acceptsN7 (controllerCopyN6 (controllerPadN6 code) n) a) :
    controllerReadN7 code.length a.2.1 = code ∧
    (∀ i : Fin n, code.length ≤ i.val → a.2.1 i = false) ∧
    ∀ j : Fin (c.cap+1), a.2.2.1 j = c.run (controllerPadN6 code) a.1 j.val := by
  rw [controllerCopyN6_done] at ha
  obtain ⟨t,rfl,_⟩ := (c.acceptsN7_iff _ a).mp ha
  obtain ⟨q,rfl⟩ := (c.finiteDecodeN7 (controllerPadN6 code)).symm.surjective t
  exact ⟨controllerPadPrefixN7 code fits,controllerPadZeroN7 code,fun _ => rfl⟩

#print axioms controllerPadInjectiveN7
#print axioms ControllerRows.acceptedPadReadN7
end Q484.Unnumbered
