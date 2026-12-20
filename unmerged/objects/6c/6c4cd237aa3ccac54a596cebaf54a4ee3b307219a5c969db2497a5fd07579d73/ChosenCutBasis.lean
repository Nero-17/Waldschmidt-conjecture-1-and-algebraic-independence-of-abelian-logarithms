import Q484.Main.SectionDimension
import Q484.General.Section
import Q484.Criterion.RationalSection
import Q484.QuantFull.SideBudget

namespace Q484.Height
open Q484.Main Q484.Readout Q484.Stopping Q484.Scales Q484.QuantTheta Module Filter
open scoped Classical

theorem chosenCutBasis {σ J : Type} [Fintype σ] [Fintype J] {k b : ℕ}
    (hb : 0 < b) (c : (Fin k → σ) → ℚ) (idx : J ≃ (Fin k → σ)) :
    ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, ∀ F : Set ((Fin k → σ) → ℤ),
      (∀ f ∈ F, ∀ y, (f y).natAbs ≤ 2^prevBits b l j) →
      2 ≤ finrank ℚ (equationSpace ℚ F) →
      equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap <
        equationSpace ℂ F →
      let U := pull idx (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))
      finrank ℚ U < finrank ℚ (equationSpace ℚ F) ∧
        ∃ n : ℕ, 0 < n ∧ ∃ B : Module.Basis (Fin n) ℤ (rationalLattice U),
          ∀ i, ‖(B i).val‖ ≤ (2:ℝ)^Scales.count b l j := by
  filter_upwards [Q484.General.section_basis hb rfl (rationalFunctional ℚ c)] with l hs
  intro j F hF dim strict U
  let V := equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)
  have drop := Q484.Criterion.rational_section_rank F c strict
  have pos : 0 < finrank ℚ V := (positive_section F _ dim drop).1
  obtain ⟨n,B,hB,hspan⟩ := hs j F hF
  let τ : V ≃ₗ[ℚ] U :=
    { toFun := fun u => ⟨u.val ∘ idx, by
        change (u.val ∘ idx) ∘ idx.symm ∈ V
        simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using u.property⟩
      invFun := fun u => ⟨u.val ∘ idx.symm,u.property⟩
      left_inv := by intro u; ext j; simp
      right_inv := by intro u; ext j; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hn : 0 < n := by
    by_contra! hz
    have he : n = 0 := Nat.eq_zero_of_le_zero hz
    subst n
    have hv : V = ⊥ := by simpa using hspan
    rw [hv] at pos
    simpa using pos
  refine ⟨τ.finrank_eq ▸ (show finrank ℚ V < _ from drop),n,hn,B.map (latticeEquiv idx V),?_⟩
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  change ‖(B i).val (idx a)‖ ≤ _
  rw [Int.norm_eq_abs]
  exact_mod_cast hB i (idx a)

#print axioms chosenCutBasis
end Q484.Height

