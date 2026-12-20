import Mathlib

namespace Q484.Unnumbered

theorem chordConstantN6 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (r : G ≃+ H) (U : Set G) (hU : U.Infinite) (f : G → H)
    (chord : ∀ u ∈ U, ∀ v ∈ U, v - u ≠ 0 → r (v - u) ≠ f u →
      r (v - u) ≠ -(f u) → f v = r (v - u) + f u) :
    ∃ c : H, ∀ u ∈ U, f u = r u + c := by
  let bad (u : G) : Set G := {u, r.symm (f u) + u, r.symm (-(f u)) + u}
  have finite (u : G) : (bad u).Finite := by
    unfold bad
    exact ((Set.finite_singleton _).insert _).insert _
  have step (u : G) (hu : u ∈ U) (v : G) (hv : v ∈ U) (h : v ∉ bad u) :
      f v - r v = f u - r u := by
    have avoid (y : H) (hy : r.symm y + u ∈ bad u) : r (v-u) ≠ y := by
      intro he
      have ev : v = r.symm y + u := by rw [← he, r.symm_apply_apply, sub_add_cancel]
      exact h (ev.symm ▸ hy)
    have ne : v-u ≠ 0 := by
      intro he
      exact h (by rw [sub_eq_zero.mp he]; exact Set.mem_insert _ _)
    rw [chord u hu v hv ne (avoid _ (by simp [bad])) (avoid _ (by simp [bad])), map_sub]
    abel
  obtain ⟨a,ha⟩ := hU.nonempty
  refine ⟨f a - r a, fun u hu => ?_⟩
  obtain ⟨v,hv,hbad⟩ := hU.exists_notMem_finite ((finite u).union (finite a))
  have he := (step u hu v hv (fun h => hbad (Or.inl h))).symm.trans
    (step a ha v hv (fun h => hbad (Or.inr h)))
  rw [← he]
  abel

#print axioms chordConstantN6
end Q484.Unnumbered
