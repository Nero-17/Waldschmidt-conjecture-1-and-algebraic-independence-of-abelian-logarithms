import Q484.CrystalFull.JetModelHenselComplete

namespace Q484.CrystalFull
open IsLocalRing PowerSeries
variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem jetModelHensel_mem (x : PowerSeries R) :
    x ∈ maximalIdeal (PowerSeries R) ↔ constantCoeff x ∈ maximalIdeal R := by
  change ¬ IsUnit x ↔ ¬ IsUnit (constantCoeff x)
  rw [PowerSeries.isUnit_iff_constantCoeff]

theorem jetModelHensel (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] :
    HenselianRing (PowerSeries R) (maximalIdeal (PowerSeries R)) where
  jac := by rw [ringJacobson_eq_maximalIdeal]
  is_henselian f hm x hx hd := by
    have hunit : IsUnit (f.derivative.eval x) := by
      by_contra h
      exact hd.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr
        (show f.derivative.eval x ∈ maximalIdeal (PowerSeries R) from h))
    have h₀ : (f.map constantCoeff).eval (constantCoeff x) ∈ maximalIdeal R := by
      rw [Polynomial.eval_map_apply]
      exact (jetModelHensel_mem _).mp hx
    have h₁ : IsUnit ((f.map constantCoeff).derivative.eval (constantCoeff x)) := by
      rw [Polynomial.derivative_map,Polynomial.eval_map_apply]
      exact hunit.map constantCoeff
    obtain ⟨y,hy,hyx⟩ := HenselianRing.is_henselian (I := maximalIdeal R)
      (f.map constantCoeff) (hm.map _) (constantCoeff x) h₀
      (h₁.map (Ideal.Quotient.mk _))
    have hy' : f.eval (C y) ∈ Ideal.span {(X : PowerSeries R)} := by
      rw [Ideal.mem_span_singleton,X_dvd_iff,← Polynomial.eval_map_apply,constantCoeff_C]
      exact hy
    have he : C y - x ∈ maximalIdeal (PowerSeries R) := by
      rw [jetModelHensel_mem,map_sub,constantCoeff_C]
      exact hyx
    have h₂ : IsUnit (f.derivative.eval (C y)) := by
      let π := Ideal.Quotient.mk (maximalIdeal (PowerSeries R))
      have hπ : π (C y) = π x := Ideal.Quotient.eq.mpr he
      have hπ' : π (f.derivative.eval (C y)) = π (f.derivative.eval x) := by
        rw [← Polynomial.eval_map_apply,← Polynomial.eval_map_apply,hπ]
      by_contra h
      apply hd.ne_zero
      rw [← hπ']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    letI := jetModelHensel_complete R
    obtain ⟨z,hz,hzy⟩ := HenselianRing.is_henselian (I := Ideal.span {(X : PowerSeries R)})
      f hm (C y) hy' (h₂.map (Ideal.Quotient.mk _))
    rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at hzy
    refine ⟨z,hz,?_⟩
    rw [jetModelHensel_mem,map_sub,hzy]
    exact hyx

end Q484.CrystalFull
