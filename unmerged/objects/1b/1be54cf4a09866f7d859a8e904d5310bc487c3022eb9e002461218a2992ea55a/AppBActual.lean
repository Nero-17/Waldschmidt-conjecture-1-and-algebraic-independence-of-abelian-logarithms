import Q484.Unnumbered.AppBGrowth
import Q484.Unnumbered.AppBDecomp

namespace Q484.Unnumbered
open Real Filter Topology Asymptotics Q484.Spectral Q484.Tensor

/-- ATG (15.1), (15.2) and the controller identity cannot hold with
a fixed positive loss even along a frequent set of scales. -/
theorem appB_actual {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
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
      ∃ T : ImageTarget, Nonempty (ProbeTargetData T) ∧ ∃ a b : T.Y, T.dist a b = 2 ∧
        T.cost Bool (fun z => if z then b else a) (fun _ => Fin (2^(E i)))
          (fun x => (C (x false) (x true) : ℂ)) ≤ 2 * (E i : ℝ) - δ * E i / 2) :
    False := by
  obtain ⟨growth, poly⟩ := appB_growth h E B hh r hr he k K hb
  apply branch
  filter_upwards [he, Perimeter.terminal_no_saving h E B hh growth (k+1) poly
    (half_pos hd)] with i hi lower
  rintro ⟨Z,W,F,C,G,L,hz,first,hC,hG,hL,second,T,⟨data⟩,a,b,hab,save⟩
  have pos : 0 < (E i : ℝ) := hi.symm ▸ Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨G', L', eq, hC', hG', hL'⟩ := modular_plane_decomp (E := E i)
    (by exact_mod_cast pos) Z W F C G L hz first hC hG hL second
  have bound := lower _ rfl C G' L' eq hC' hG' hL' T data a b hab
  rw [div_mul_eq_mul_div] at bound
  exact (not_lt_of_ge save) bound

#print axioms appB_actual
end Q484.Unnumbered
