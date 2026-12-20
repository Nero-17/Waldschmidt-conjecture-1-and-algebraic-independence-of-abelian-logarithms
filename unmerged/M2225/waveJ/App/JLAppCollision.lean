import JKChar

namespace Q484.JAppEarly

/-- Appendix A, lines 5001–5008. The left inverse in the conditioning
    hypothesis already rules out every proper sum with the symmetric part.
    The Fourier phase is evaluated on the canonical residue representative. -/
theorem conditioned_sup_symmetric_eq_top {N m : ℕ} [NeZero N]
    (S W : AddSubgroup (Fin 3 → Fin 3 → ZMod N)) [Fintype S]
    (diagonal : ∀ i : Fin 3, Pi.single i (Pi.single i (1 : ZMod N)) ∈ W)
    (symmetric : ∀ i j : Fin 3,
      Pi.single i (Pi.single j (1 : ZMod N)) +
      Pi.single j (Pi.single i (1 : ZMod N)) ∈ W)
    (h : Fin 3 → Fin 3 → ℂ) (symm : ∀ i j, h i j = h j i)
    (τ : ℂ)
    (L : Matrix (Fin 3 → Fin 3 → Fin N) (S × Fin m) ℂ)
    (left : L * (Matrix.of fun (r : S × Fin m) (f : Fin 3 → Fin 3 → Fin N) =>
      Complex.exp (τ * ((∑ i, ∑ j, ((f i j).val : ZMod N) * r.1.val i j).val : ℂ) / N) *
        (∑ i, ∑ j, ((f i j).val : ℂ) * h i j) ^ r.2.val / (r.2.val.factorial : ℂ)) = 1) :
    S ⊔ W = ⊤ := by
  classical
  by_contra proper
  obtain ⟨a, b, bounds, different, labels, values⟩ :=
    proper_symmetric_collision (S ⊔ W) proper
      (fun i => (show W ≤ S ⊔ W from le_sup_right) (diagonal i))
      (fun i j => (show W ≤ S ⊔ W from le_sup_right) (symmetric i j)) h symm
  let u : Fin 3 → Fin 3 → Fin N := fun i j => ⟨a i j, (bounds i j).1⟩
  let v : Fin 3 → Fin 3 → Fin N := fun i j => ⟨b i j, (bounds i j).2⟩
  have ne : u ≠ v := by
    intro he
    apply different
    funext i j
    exact congrArg Fin.val (congrFun (congrFun he i) j)
  have ee : (1 : Matrix (Fin 3 → Fin 3 → Fin N) (Fin 3 → Fin 3 → Fin N) ℂ) u u =
      (1 : Matrix (Fin 3 → Fin 3 → Fin N) (Fin 3 → Fin 3 → Fin N) ℂ) u v := by
    rw [← left, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro r _
    have eq := labels r.1.val ((show S ≤ S ⊔ W from le_sup_left) r.1.property)
    simp only [Matrix.of_apply, u, v, eq, values]
  simpa [Matrix.one_apply, ne] using ee

end Q484.JAppEarly
