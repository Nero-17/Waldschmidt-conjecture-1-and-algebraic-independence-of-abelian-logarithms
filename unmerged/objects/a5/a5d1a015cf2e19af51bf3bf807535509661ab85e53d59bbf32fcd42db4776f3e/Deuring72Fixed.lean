import Q484.Crystal.Weierstrass

namespace Q484.Crystal
open PowerSeries IsLocalRing

/-- The fixed point, its finite coefficient field and the nonscalar lift
are all chosen at the same parameter. The specialization map is on the
ring of endomorphisms defined over the good model. -/
theorem deuring72_fixed_nonscalar {A F K S : Type*}
    [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [Field F] [NormedField K] [Algebra F K] [CompleteSpace K] [IsAlgClosed K]
    [Ring S] (i : A →+* F) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (s : PowerSeries A) (hzero : residue A (constantCoeff s) = 0)
    (hne : s.map (residue A) - X ≠ 0)
    (α : S) (ns : ∀ n : ℤ, α ≠ n) (m : ℤ)
    (R : K → Type*) [∀ z, Ring (R z)] (sp : ∀ z, R z →+* S)
    (Iso : K → Type*) (fixed : ∀ z : K, ‖z‖ < 1 →
      HasSum (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) z → Nonempty (Iso z))
    (compose : ∀ z, Iso z → R z) (red : ∀ z f, sp z (compose z f) = α + (m : S)) :
    ∃ z : K, ‖z‖ < 1 ∧ HasSum (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) z ∧
      IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) ∧
      ∃ f : Iso z, ∃ a : R z, a = compose z f - (m : R z) ∧ sp z a = α ∧
        ∀ n : ℤ, a ≠ n := by
  have hg : (s - X).map (residue A) ≠ 0 := by
    rw [map_sub, PowerSeries.map_X]
    exact hne
  have hc : coeff 0 ((s - X).map (residue A)) = 0 := by
    rw [coeff_map, coeff_zero_eq_constantCoeff, map_sub, constantCoeff_X, sub_zero]
    exact hzero
  obtain ⟨z,hz,hs,ha,hd⟩ := weierstrass_finite_fixed_point i ultra hb hr s hg hc
  obtain ⟨f⟩ := fixed z hz hs
  have he : sp z (compose z f - (m : R z)) = α := by
    rw [map_sub, map_intCast, red, add_sub_cancel_right]
  refine ⟨z,hz,hs,ha,hd,f,_,rfl,he,?_⟩
  intro n hn
  apply ns n
  exact he.symm.trans ((congrArg (sp z) hn).trans (map_intCast (sp z) n))

#print axioms deuring72_fixed_nonscalar
end Q484.Crystal
