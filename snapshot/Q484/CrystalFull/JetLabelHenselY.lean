import Q484.CrystalFull.JetLabelHensel

namespace Q484.CrystalFull
open IsLocalRing Polynomial WeierstrassCurve.Affine

variable {A : Type} [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)]

theorem jetLabelSimpleRoot (f : A[X]) (hm : f.Monic) (x : ResidueField A)
    (hx : f.eval₂ (residue A) x = 0) (hd : f.derivative.eval₂ (residue A) x ≠ 0) :
    ∃ z, f.eval z = 0 ∧ residue A z = x := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective (residue A) from residue_surjective) x
  rw [eval₂_at_apply] at hx hd
  have h₀ : f.eval a ∈ maximalIdeal A := Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨z,hz,he⟩ := HenselianRing.is_henselian (I := maximalIdeal A) f hm a h₀
    ((isUnit_iff_ne_zero.mpr hd : IsUnit (residue A (f.derivative.eval a))))
  exact ⟨z,hz,Ideal.Quotient.eq.mpr he⟩

theorem jetLabelHenselY (W : WeierstrassCurve A) (a : A) (y : ResidueField A)
    (h : (W.map (residue A)).toAffine.Equation (residue A a) y)
    (good : 2*y + residue A W.a₁*residue A a + residue A W.a₃ ≠ 0) :
    ∃ b : A, W.toAffine.Equation a b ∧ residue A b = y := by
  let f : A[X] := X^2 + (C (W.a₁*a + W.a₃)*X - C (a^3 + W.a₂*a^2 + W.a₄*a + W.a₆))
  have hm : f.Monic := by
    unfold f
    apply monic_X_pow_add
    compute_degree!
  have hz : f.eval₂ (residue A) y = 0 := by
    simp only [f,eval₂_add,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_C,eval₂_X,
      map_add,map_mul,map_pow]
    rw [equation_iff] at h
    simp only [WeierstrassCurve.map,WeierstrassCurve.toAffine] at h
    linear_combination h
  have hd : f.derivative.eval₂ (residue A) y ≠ 0 := by
    simpa [f,derivative_mul,derivative_pow,add_assoc,map_ofNat] using good
  obtain ⟨b,hb,red⟩ := jetLabelSimpleRoot f hm y hz hd
  refine ⟨b,?_,red⟩
  rw [equation_iff]
  simp only [f,eval_add,eval_mul,eval_pow,eval_sub,eval_C,eval_X] at hb
  linear_combination hb

end Q484.CrystalFull
