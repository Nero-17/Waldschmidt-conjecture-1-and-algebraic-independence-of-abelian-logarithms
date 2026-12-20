import Q484.HeightFull.VectorCoefficientsUniform

namespace Q484.HeightFull
open NumberField Q484.Local MvPolynomial Q484.AddChange Q484.Height
open scoped NumberField

theorem n7CommonDen30 {F T : Type} [Field F] [NumberField F] [Fintype T]
    (x : T → Fˣ) :
    ∃ c : ℕ, 0 < c ∧ ∀ t, IsIntegral ℤ ((c : F) * (x t : F)) ∧
      IsIntegral ℤ ((c : F) * (x t : F)⁻¹) := by
  classical
  let a : T × Bool → F := fun i => if i.2 then (x i.1 : F) else (x i.1 : F)⁻¹
  let W : T × Bool → Unit → MvPolynomial Unit F := fun i _ => C (a i)
  obtain ⟨_, c, _, hc, _, h⟩ := fixedW_envelope W
  obtain ⟨_, _, _, clear⟩ := h F
  have each (i : T × Bool) : IsIntegral ℤ ((c : F) * a i) := by
    have hi := clear i () 0
    simp only [W, coeff_map, coeff_C, if_true, Algebra.algebraMap_self_apply] at hi
    obtain ⟨b, hb⟩ := hi c (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hb
    rw [hb]
    exact b.property
  exact ⟨c, hc, fun t => ⟨each (t, true), each (t, false)⟩⟩

#print axioms n7CommonDen30
end Q484.HeightFull
