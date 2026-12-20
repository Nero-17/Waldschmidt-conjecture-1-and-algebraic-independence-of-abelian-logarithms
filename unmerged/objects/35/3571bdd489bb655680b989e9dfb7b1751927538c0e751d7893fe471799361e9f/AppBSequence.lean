import Q484.Perimeter.DetTerminal

namespace Q484.Unnumbered
open Real Filter Topology Q484.Spectral Q484.Tensor

/-- Appendix B, final step. Eventual witnesses of a fixed positive
saving contradict the determinant bound. The sites may vary with the index. -/
theorem modular_plane_sequence {ι : Type*} {l : Filter ι} [l.NeBot]
    (h E B : ι → ℕ) (hh : Tendsto h l atTop)
    (growth : Tendsto (fun i => log (E i : ℝ) / h i) l (𝓝 (log 2)))
    (k : ℕ) (poly : ∀ᶠ i in l, (B i : ℝ) / E i ≤ (h i : ℝ)^k)
    {c : ℝ} (hc : 0 < c)
    (decomp : ∀ᶠ i in l, ∃ d : ℕ, d = 2^(E i) ∧
      ∃ C G L : Matrix (Fin d) (Fin d) ℝ, 1 = C + G + L ∧
      (∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C u v = a) ∧
      (∀ u v, ∃ a : ℤ, G u v = (2:ℝ)^(4*E i) * a) ∧
      (∀ u v, |L u v| ≤ 1/(2:ℝ)^(4*E i)) ∧
      ∃ T : ImageTarget, Nonempty (ProbeTargetData T) ∧ ∃ a b : T.Y, T.dist a b = 2 ∧
        T.cost Bool (fun z => if z then b else a) (fun _ => Fin d)
          (fun x => (C (x false) (x true) : ℂ)) ≤ 2 * (E i : ℝ) - c * E i) :
    False := by
  obtain ⟨i, lower, d, hd, C, G, L, eq, hC, hG, hL, T, ⟨data⟩, a, b, hab, save⟩ :=
    ((Perimeter.terminal_no_saving h E B hh growth k poly hc).and decomp).exists
  exact (not_lt_of_ge save) (lower d hd C G L eq hC hG hL T data a b hab)

end Q484.Unnumbered

#print axioms Q484.Unnumbered.modular_plane_sequence
