import Mathlib

namespace Q484.Crystal

variable {P G : Type*} [Zero P] [One G]

noncomputable def exceptionNeroOrigin
    (e : {x : P // x ≠ 0} ≃ {g : G // g ≠ 1}) (x : P) : G := by
  classical
  exact if h : x ≠ 0 then (e ⟨x, h⟩).val else 1

@[simp] theorem exceptionNeroOrigin_zero
    (e : {x : P // x ≠ 0} ≃ {g : G // g ≠ 1}) :
    exceptionNeroOrigin e 0 = 1 := by
  simp [exceptionNeroOrigin]

theorem exceptionNeroOrigin_apply
    (e : {x : P // x ≠ 0} ≃ {g : G // g ≠ 1}) {x : P} (hx : x ≠ 0) :
    exceptionNeroOrigin e x = (e ⟨x, hx⟩).val := by
  simp [exceptionNeroOrigin, hx]

theorem exceptionNeroOrigin_bijOn
    (e : {x : P // x ≠ 0} ≃ {g : G // g ≠ 1}) :
    Set.BijOn (exceptionNeroOrigin e) {x | x ≠ 0} {g | g ≠ 1} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [exceptionNeroOrigin_apply e hx]
    exact (e ⟨x, hx⟩).property
  · intro x hx y hy h
    rw [exceptionNeroOrigin_apply e hx, exceptionNeroOrigin_apply e hy] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h :
      e ⟨x, hx⟩ = e ⟨y, hy⟩))
  · intro g hg
    obtain ⟨x, hx⟩ := e.surjective ⟨g, hg⟩
    refine ⟨x.val, x.property, ?_⟩
    rw [exceptionNeroOrigin_apply e x.property]
    exact congrArg Subtype.val hx

end Q484.Crystal
