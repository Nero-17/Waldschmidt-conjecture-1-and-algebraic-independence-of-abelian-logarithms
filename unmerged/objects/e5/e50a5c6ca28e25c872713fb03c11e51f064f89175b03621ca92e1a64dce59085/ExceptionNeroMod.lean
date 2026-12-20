import Q484.Crystal.ExceptionNeroPeterFull

namespace Q484.Crystal
variable {I : Type} [Fintype I] {ℓ : ℕ} [Fact ℓ.Prime]

theorem exceptionNeroMod (n : I → ℕ) (hn : ∀ i, n i < ℓ) :
    Submodule.span (ZMod ℓ) (Set.range (fun M : I → NeroSL (ZMod ℓ) =>
      fun a : ∀ i, NeroPeterIndex (n i) =>
        ∏ i, fourPeterEntry (M i).val (a i).1.val (a i).2.1.val (a i).2.2.val)) = ⊤ := by
  classical
  have nodes (i : I) : Nonempty (Fin (n i + 1) ↪ ZMod ℓ) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ZMod.card]
    exact hn i
  apply exceptionNeroPeterFull n (fun i => Classical.choice (nodes i))
  intro i d hd j hz
  have hdiv : ℓ ∣ d.choose j.val := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hfac : ℓ ∣ d.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
  exact (Nat.not_le_of_gt (lt_of_le_of_lt hd (hn i)))
    ((Fact.out : ℓ.Prime).dvd_factorial.mp hfac)

theorem exceptionNeroModGroup {Γ : Type} (n : I → ℕ) (hn : ∀ i, n i < ℓ)
    (G : Γ → I → NeroSL (ZMod ℓ)) (hG : Function.Surjective G) :
    Submodule.span (ZMod ℓ) (Set.range (fun γ : Γ =>
      fun a : ∀ i, NeroPeterIndex (n i) =>
        ∏ i, fourPeterEntry (G γ i).val (a i).1.val (a i).2.1.val (a i).2.2.val)) = ⊤ := by
  apply top_unique
  rw [← exceptionNeroMod n hn]
  apply Submodule.span_mono
  rintro _ ⟨M, rfl⟩
  obtain ⟨γ, rfl⟩ := hG M
  exact ⟨γ, rfl⟩

#print axioms exceptionNeroMod
#print axioms exceptionNeroModGroup
end Q484.Crystal
