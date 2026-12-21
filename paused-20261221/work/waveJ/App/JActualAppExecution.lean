import JActualAppPage74
import JU31Frame

namespace Q484.Unnumbered
open Real Filter Asymptotics

theorem originalFrameExecution (h E : ℕ → ℕ) (hh : Tendsto h atTop atTop)
    (r : ℕ → ℝ) (hr : r =o[atTop] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in atTop, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ) (hK : 0 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (flat : Set RealSpectrumN6) (hflat : flat.Nonempty)
    (U : ℕ → Type) (u : ∀ i, U i)
    (Z A F : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in atTop, ∀ w : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i w - A i w = C + G + L ∧
      (∀ a b, ∃ j : ℕ, (j : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k) ∧
        ∃ t : ℤ, (2:ℝ)^j * C a b = t) ∧
      (∀ a b, ∃ t : ℤ, G a b = (2:ℝ)^(100*E i) * t) ∧
      (∀ a b, |L a b| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : ↥flat =>
        2 * (log (q.val.value C) / log 2))) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (second : ∀ᶠ i in atTop, ∀ a b, ∃ t : ℤ,
      |F i (u i) a b - A i (u i) a b - (2:ℝ)^(20*E i) * t| ≤ 1/(2:ℝ)^(19*E i))
    (identity : ∀ᶠ i in atTop, Z i (u i) = 1 + F i (u i)) : False := by
  apply noSavingOnOriginalFrame h E hh r hr he k K hK hd flat hflat
  apply Eventually.frequently
  filter_upwards [first,second,identity,he] with i h₁ h₂ hframe hexp
  obtain ⟨C,G,L,eq,den,hG,hL,save⟩ := h₁ (u i)
  refine ⟨C,den,?_,save⟩
  intro a b
  have hpos : (0:ℝ) < E i := hexp.symm ▸ Real.rpow_pos_of_pos (by norm_num) _
  refine u31_frame_entry (E := E i) (by exact_mod_cast hpos)
    (target := (1 : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ) a b) (C := C a b)
    (Z := Z i (u i) a b) (F := F i (u i) a b) (accelerated := A i (u i) a b)
    (by rw [hframe,Matrix.add_apply]) ?_ (h₂ a b)
  obtain ⟨t,ht⟩ := hG a b
  refine ⟨t,?_⟩
  have hentry := congrArg (fun X => X a b) eq
  simp only [Matrix.sub_apply,Matrix.add_apply] at hentry
  rw [show Z i (u i) a b - A i (u i) a b - C a b - (2:ℝ)^(100*E i)*t =
    L a b by rw [hentry,ht]; ring]
  exact hL a b

#print axioms originalFrameExecution
end Q484.Unnumbered
