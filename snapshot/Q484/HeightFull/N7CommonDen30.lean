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
  let P : T × Bool → MvPolynomial Unit F := fun i => C (a i)
  obtain ⟨c, hc, clear⟩ := Q484.Readout.constantDen P
  have each (i : T × Bool) : IsIntegral ℤ ((c : F) * a i) := by
    have hane : a i ≠ 0 := by simp only [a]; split <;> simp
    have hi := clear F i 0 (by simp [P, hane])
    obtain ⟨b, hb⟩ := hi c (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hb
    have hb' : (c : F) * a i = algebraMap (𝓞 F) F b := by
      simpa [P, coeff_C, Algebra.algebraMap_self_apply] using hb
    rw [hb']
    exact b.property
  exact ⟨c, hc, fun t => ⟨each (t, true), each (t, false)⟩⟩
end Q484.HeightFull