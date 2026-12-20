import Q484.Unnumbered.AppBGrowth
import Q484.Unnumbered.AppBDecomp

namespace Q484.Unnumbered
open Q484.Perimeter Real Filter Topology Asymptotics Q484.Spectral Q484.Tensor

/-- ATG (15.1), (15.2) and the controller identity cannot hold with
a fixed positive loss even along a frequent set of scales. -/
theorem appB_rank_actual {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (branch : ∃ᶠ i in l, ∃ Z W F C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z = 1 + F ∧ Z - W = C + G + L ∧
      (∀ u v, ∃ a : ℤ, (2:ℝ)^(B i) * C u v = a) ∧
      (∀ u v, ∃ a : ℤ, G u v = (2:ℝ)^(100*E i) * a) ∧
      (∀ u v, |L u v| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (∀ u v, ∃ a : ℤ, |F u v - W u v - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(19*E i)) ∧
      (0 < C.rank → 2 * (log (C.rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2)) :
    False := by
  obtain ⟨growth, poly⟩ := appB_growth h E B hh r hr he k K hb
  apply branch
  filter_upwards [growth_dominates h E hh growth, hh.eventually (eventually_ge_atTop 1),
    hh.eventually (detLossSmall (k+1) (half_pos hd)), poly] with i hE hi loss hpoly
  rintro ⟨Z,W,F,C,G,L,hz,first,hC,hG,hL,second,save⟩
  obtain ⟨G', L', eq, hC', hG', hL'⟩ := modular_plane_decomp (E := E i)
    (hi.trans hE) Z W F C G L hz first hC hG hL second
  obtain ⟨hr,hrank⟩ := (determinant_rank (E:=E i) rfl (hi.trans hE) C G' L' eq hC' hG' hL').2.2.2
  have bound := lt_of_lt_of_le (sub_lt_sub_left (loss (E i) (B i) hE hpoly) _) hrank
  rw [div_mul_eq_mul_div] at bound
  exact (not_lt_of_ge (save hr)) bound

#print axioms appB_rank_actual
end Q484.Unnumbered
