import Q484.Unnumbered.AppBPinMultiplicityN7

namespace Q484.Unnumbered.PinsActualN7
open scoped Classical
noncomputable section
variable (D : PinsActualN7) {n : ℕ} (rows : ∀ v, ControllerRows n (D.Legal v))
  (v : D.V) (u : Fin n → Bool)

/-- The input label is read from the trace before either output tape is projected. -/
def inputWordN8 (t : (rows v).Trace u) : D.Descriptor × D.Selector :=
  ((rows v).decode u t).val.swap

theorem recoverWordN8 (q : D.Legal v) :
    D.inputWordN8 rows v u ((rows v).encode u q) = (q.val.2,q.val.1) := rfl

theorem wordInjectiveN8 : Function.Injective (D.inputWordN8 rows v u) := by
  intro t s h
  apply ((rows v).decode u).injective
  apply Subtype.ext
  simpa only [inputWordN8, Prod.swap_swap] using congrArg Prod.swap h

theorem samePinsDistinctN8 (q r : D.Legal v)
    (pins : (rows v).tape q = (rows v).tape r)
    (labels : q.val.2 ≠ r.val.2 ∨ q.val.1 ≠ r.val.1) :
    (rows v).encode u q ≠ (rows v).encode u r ∧
    2 ≤ D.pinMultiplicityN7 rows v ((rows v).tape q) := by
  have ne : q ≠ r := by
    intro h
    subst r
    exact labels.elim (fun h => h rfl) (fun h => h rfl)
  refine ⟨fun h => ne (congrArg (fun t => (rows v).decode u t) h), ?_⟩
  unfold pinMultiplicityN7
  have sub : ({q,r} : Finset (D.Legal v)) ⊆
      Finset.univ.filter (fun s => (rows v).tape s = (rows v).tape q) := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp
    · simp [pins]
  simpa [ne] using Finset.card_le_card sub

theorem binarySelectorN8 (k : ℕ) (size : Fintype.card D.Selector = 2 ^ k) :
    ∃ e : D.Selector ≃ (Fin k → Bool),
      (∀ q : D.Legal v,
        let t := (rows v).encode u q
        let w := List.ofFn (e (D.inputWordN8 rows v u t).2)
        w.length = k ∧ e.symm (e (D.inputWordN8 rows v u t).2) = q.val.1) ∧
      ∀ m : ℕ, (D.Selector ≃ (Fin m → Bool)) → m = k := by
  have card (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  let e := Fintype.equivOfCardEq (size.trans (card k).symm)
  refine ⟨e,fun q => ?_,fun m f => ?_⟩
  · exact ⟨List.length_ofFn, e.symm_apply_apply q.val.1⟩
  · have h : (2 : ℕ) ^ m = 2 ^ k :=
      (card m).symm.trans ((Fintype.card_congr f).symm.trans size)
    exact (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective h

end
#print axioms samePinsDistinctN8
#print axioms binarySelectorN8
end Q484.Unnumbered.PinsActualN7
