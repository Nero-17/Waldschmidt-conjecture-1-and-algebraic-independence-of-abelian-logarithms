import Q484.Crystal.ExceptionNeroFirstSmallShearsN7

namespace Q484.Crystal.NeroFirstCopy

theorem localShear23 {K I L : Type} [Field K] (S : Subfield K)
    (V : I × Fin 4 → Matrix (Fin 2) (Fin 2) K) (f : L → I × Fin 4)
    (det : ∀ a, (V a).det = 1) (small : ∀ a r c, V a r c ∈ S) :
    ∃ Γ : L × Fin 5 → S, (∀ l, fiveShears (fun i => S.subtype (Γ (l,i))) = V (f l)) ∧
      ∀ l l', V (f l) = V (f l') → ∀ i, Γ (l,i) = Γ (l',i) := by
  classical
  let rep : Set.range V → I × Fin 4 := fun M => Classical.choose M.property
  have hrep (M : Set.range V) : V (rep M) = M.val := Classical.choose_spec M.property
  let key : L → Set.range V := fun l => ⟨V (f l), f l, rfl⟩
  obtain ⟨Γ, hΓ, he⟩ := firstSmallShearsN7 S.subtype V (rep ∘ key) det
    (fun a r c => ⟨⟨V a r c, small a r c⟩, rfl⟩)
  refine ⟨Γ, fun l => (hΓ l).trans (hrep (key l)), ?_⟩
  intro l l' h
  exact he l l' (congrArg rep (show key l = key l' from Subtype.ext h))

#print axioms localShear23
end Q484.Crystal.NeroFirstCopy
