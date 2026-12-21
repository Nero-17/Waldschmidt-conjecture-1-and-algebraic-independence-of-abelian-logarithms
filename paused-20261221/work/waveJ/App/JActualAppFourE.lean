import Q484.Unnumbered.AppBExec00Price
namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral Q484.Perimeter

theorem noSavingAtFourE {ι : Type*} {l : Filter ι} (h E : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ) (hK : 0 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (saving : ∃ᶠ i in l, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      1 = C + G + L ∧
      (∀ u v, ∃ b : ℕ, (b : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k) ∧
        ∃ a : ℤ, (2:ℝ)^b * C u v = a) ∧
      (∀ u v, ∃ a : ℤ, G u v = (2:ℝ)^(4*E i) * a) ∧
      (∀ u v, |L u v| ≤ 1/(2:ℝ)^(4*E i)) ∧
      (C ≠ 0 → 2 * (log (C.rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i)) :
    False := by
  let B := fun i => ⌊(E i : ℝ) * (K * (h i : ℝ)^k)⌋₊
  have hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k) :=
    Eventually.of_forall fun i => Nat.floor_le (by positivity)
  obtain ⟨growth,_⟩ := appB_growth h E B hh r hr he k K hb
  apply saving
  filter_upwards [appBExec00Real h E B hh r hr he k K hb hd,
    growth_dominates h E hh growth, hh.eventually (eventually_ge_atTop 1)] with i lower hE hi
  rintro ⟨C,G,L,eq,den,hG,hL,save⟩
  have hC : ∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C u v = a := by
    intro u v
    obtain ⟨b,hb',a,ha⟩ := den u v
    have hle : b ≤ B i := Nat.le_floor hb'
    refine ⟨(2:ℤ)^(B i - b) * a, ?_⟩
    push_cast
    rw [← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  have pos := (determinant_rank (E := E i) rfl (hi.trans hE) C G L eq hC hG hL).2.2.2.1
  have lo := lower C G L eq hC hG hL rankSpectrumN6
  rw [realSpectrumRankN6] at lo
  exact (not_lt_of_ge (save (by intro hc; simp [hc] at pos))) lo

#print axioms noSavingAtFourE
end Q484.Unnumbered
