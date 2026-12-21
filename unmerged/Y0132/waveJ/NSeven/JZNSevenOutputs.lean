import JXNSevenOutputs
import JZNSevenDomain
import JZNSevenCoord
import JZNSevenRadius
open Filter Topology
namespace Q484.AddGauss
theorem jzNSeven_log_chart {V L : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    [IsUltrametricDist V] [NontriviallyNormedField L] [NormedSpace L V]
    (F : V → V → V) (p : ℕ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : C * r < ‖(p : L)‖) (hr0 : 0 < r) (hp : ‖(p : L)‖ < 1)
    (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖)
    (comm : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → F x y = F y x)
    (assoc : ∀ x y z, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖z‖ ≤ r → F (F x y) z = F x (F y z)) :
    ∃ g : V → V, g 0 = 0 ∧ (∀ x, ‖x‖ ≤ r → Tendsto (fun n : ℕ => ((p : L) ^ n)⁻¹ •
      (fun z => n7_recursive_multiple F z p)^[n] x) atTop (𝓝 (g x))) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y) ∧
      (∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖) ∧
      HasStrictFDerivAt g (ContinuousLinearMap.id L V) 0 ∧
      ∃ e : V → V, HasStrictFDerivAt e (ContinuousLinearMap.id L V) 0 ∧
        (∀ᶠ x in 𝓝 (0 : V), e (g x) = x) ∧ (∀ᶠ y in 𝓝 (0 : V), g (e y) = y) := by
  obtain ⟨quad,closed,_⟩ := jzNSeven_group_control F C r hC (hr.trans hp).le h0 hF
  obtain ⟨g,_,lim,law⟩ := n7_exists_local_log (L := L) F p C r hC hr hp quad closed comm assoc
  obtain ⟨f,hf,iso,_⟩ := jzNSeven_multiple_limit (L := L) F p C r hC hr hp h0 hF
  have eq (x : V) (hx : ‖x‖ ≤ r) : g x = f x := tendsto_nhds_unique (lim x hx) (hf x hx).1
  have hd := jzNSeven_multiple_strict (L := L) F p C r hC hr hr0 hp h0 hF g lim
  have hz : ‖(0 : V)‖ ≤ r := by simpa using hr0.le
  have hg := law 0 0 hz hz
  rw [h0] at hg
  have hg0 : g 0 = 0 := add_left_cancel (show g 0 + g 0 = g 0 + 0 by rw [add_zero]; exact hg.symm)
  refine ⟨g,hg0,lim,law,?_,hd,?_⟩
  · intro x y hx hy
    rw [eq x hx, eq y hy, iso x y hx hy]
  · have hi : HasStrictFDerivAt g (ContinuousLinearEquiv.refl L V : V →L[L] V) 0 := hd
    refine ⟨hi.localInverse _ _ _, ?_, hi.eventually_left_inverse, ?_⟩
    · have he := hi.to_localInverse
      rw [hg0] at he
      exact he
    · simpa only [hg0] using hi.eventually_right_inverse
end Q484.AddGauss
