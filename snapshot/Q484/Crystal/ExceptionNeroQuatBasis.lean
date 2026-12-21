import Q484.Crystal.ExceptionNeroQuatNorm

namespace Q484.Crystal.NeroFirstCopy

theorem quatBasis {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (dim : Module.finrank ℚ D = 4) (w j : D) (hw : w^2 = -3)
    (hj : j^2 = -1) (ha : j*w = -(w*j)) :
    ∀ x : D, ∃ a b c d : ℚ, x = a • (1:D)+b • w+c • j+d • (w*j) := by
  haveI : Nontrivial D := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℚ D by omega)
  let f : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] D :=
    { toFun := fun t => t.1 • (1:D) + t.2.1 • w + t.2.2.1 • j + t.2.2.2 • (w*j)
      map_add' := by
        intro s t
        change (s.1+t.1) • (1:D) + (s.2.1+t.2.1) • w +
          (s.2.2.1+t.2.2.1) • j + (s.2.2.2+t.2.2.2) • (w*j) = _
        simp only [add_smul]
        abel
      map_smul' := by
        intro r t
        change (r*t.1) • (1:D) + (r*t.2.1) • w + (r*t.2.2.1) • j +
          (r*t.2.2.2) • (w*j) = r • (t.1 • (1:D) + t.2.1 • w +
            t.2.2.1 • j + t.2.2.2 • (w*j))
        simp only [smul_add, smul_smul] }
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b,c,d⟩ h
    change a • (1:D) + b • w + c • j + d • (w*j) = 0 at h
    have hn := quatNorm w j hw hj ha a b c d
    rw [h, zero_mul] at hn
    have hz := (smul_eq_zero.mp hn.symm).resolve_right (one_ne_zero : (1:D) ≠ 0)
    have ha' : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb' : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc' : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd' : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst a
    subst b
    subst c
    subst d
    rfl
  have he : Module.finrank ℚ (ℚ × ℚ × ℚ × ℚ) = Module.finrank ℚ D := by
    simp [Module.finrank_prod, dim]
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  intro x
  obtain ⟨⟨a,b,c,d⟩,hx⟩ := hs x
  exact ⟨a,b,c,d,hx.symm⟩

#print axioms quatBasis
end Q484.Crystal.NeroFirstCopy
