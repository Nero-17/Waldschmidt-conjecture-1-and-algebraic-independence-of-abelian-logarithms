import JZNSevenOutputs
import JACNSevenCoord
open Filter Topology
namespace Q484.AddGauss
theorem jahNSeven_log_basis {V L W : Type*} [NontriviallyNormedField L] [NormedAddCommGroup W] [NormedSpace L W] [NormedAddCommGroup V] [CompleteSpace V]
    [IsUltrametricDist V] [NormedSpace L V]
    (T : V ≃L[L] W) (F : V → V → V) (p : ℕ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : C * r < ‖(p : L)‖) (hr0 : 0 < r) (hp : ‖(p : L)‖ < 1)
    (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖)
    (comm : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖z‖ ≤ r → F (F x y) z = F x (F y z)) :
    ∃ g e : V → V, g 0 = 0 ∧ e 0 = 0 ∧
      (∀ x, ‖x‖ ≤ r → Tendsto (fun n : ℕ => ((p : L) ^ n)⁻¹ •
        (fun z => n7_recursive_multiple F z p)^[n] x) atTop (𝓝 (g x))) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      HasStrictFDerivAt g (ContinuousLinearMap.id L V) 0 ∧
      HasStrictFDerivAt e (ContinuousLinearMap.id L V) 0 ∧
      (∀ᶠ x in 𝓝 (0 : V), e (g x) = x) ∧
      (∀ᶠ x in 𝓝 (0 : V), g (e x) = x) ∧
      HasStrictFDerivAt ((T ∘ g) ∘ T.symm) (ContinuousLinearMap.id L W) 0 ∧
      HasStrictFDerivAt ((T ∘ e) ∘ T.symm) (ContinuousLinearMap.id L W) 0 ∧
      ∃ s : ℝ, 0 < s ∧ s < r ∧ ∀ y : W, ‖y‖ ≤ s →
        ‖T.symm y‖ < r ∧
        (T ∘ e ∘ T.symm) ((T ∘ g ∘ T.symm) y) = y ∧
        (T ∘ g ∘ T.symm) ((T ∘ e ∘ T.symm) y) = y := by
  obtain ⟨g, hg0, lim, law, iso, hd, e, _, he, hg⟩ :=
    jzNSeven_log_chart (L := L) F p C r hC hr hr0 hp h0 hF comm assoc
  have he0 : e 0 = 0 := by simpa only [hg0] using he.self_of_nhds
  have de := jaaNSeven_left_inverse_strict hg0 hd he
  exact ⟨g, e, hg0, he0, lim, law, iso, hd, de, he, hg,
    (jabNSeven_inverse_change_basis he0 de hg T).2,
    jacNSeven_basis_closed_inverse hg0 hd he hg T hr0⟩

end Q484.AddGauss
