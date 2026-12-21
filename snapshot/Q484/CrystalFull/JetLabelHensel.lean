import Q484.CrystalFull.JetLabelAux

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Polynomial WeierstrassCurve.Affine

set_option maxHeartbeats 1800000 in
theorem jetLabelAuxHensel {A F : Type} [CommRing A] [IsLocalRing A]
    [HenselianRing A (maximalIdeal A)] [IsAlgClosed (ResidueField A)]
    [Infinite (ResidueField A)] [DecidableEq (ResidueField A)] [Field F] [DecidableEq F]
    (W : WeierstrassCurve A) (ι : A →+* F)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
    (source : E = W.map ι) (special : D = W.map (residue A))
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue ι (residue A) E D r) : JetLabelAux E D r := by
  subst E D
  let D := (W.map (residue A)).toAffine
  let : Infinite D.Point := infinite_affine_points D
  obtain ⟨T,nt,_,good⟩ := (trace_no_two_torsion D 0).exists
  cases T with
  | zero => exact (nt rfl).elim
  | some x y h =>
    obtain ⟨a,ha⟩ := (show Function.Surjective (residue A) from residue_surjective) x
    obtain ⟨b,hb⟩ := (show Function.Surjective (residue A) from residue_surjective) y
    let f : A[X] := X^2 + (C (W.a₁*a + W.a₃)*X -
      C (a^3 + W.a₂*a^2 + W.a₄*a + W.a₆))
    have hm : f.Monic := by
      unfold f
      apply monic_X_pow_add
      compute_degree!
    have h₀ : f.eval b ∈ maximalIdeal A := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change residue A (f.eval b) = 0
      simp only [f,eval_add,eval_mul,eval_pow,eval_sub,eval_C,eval_X,
        map_add,map_mul,map_pow,map_sub,ha,hb]
      have eq := (D.equation_iff x y).mp h.1
      simp only [D,WeierstrassCurve.map,WeierstrassCurve.toAffine] at eq
      linear_combination eq
    have hd : IsUnit (f.derivative.eval b) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      change 2*y + residue A W.a₁*x + residue A W.a₃ ≠ 0 at good
      simpa [f,derivative_mul,derivative_pow,ha,hb,add_assoc,map_ofNat] using good
    obtain ⟨z,hz,he⟩ := HenselianRing.is_henselian (I := maximalIdeal A) f hm b h₀
      (hd.map (Ideal.Quotient.mk _))
    have red : residue A z = y := (show residue A z = residue A b from
      Ideal.Quotient.eq.mpr he).trans hb
    have law : W.toAffine.Equation a z := by
      rw [equation_iff]
      simp only [IsRoot,f,eval_add,eval_mul,eval_pow,eval_sub,eval_C,eval_X] at hz
      linear_combination hz
    have ns : (W.map ι).toAffine.Nonsingular (ι a) (ι z) :=
      equation_iff_nonsingular.mp (law.map ι)
    obtain ⟨hh,eq⟩ := hr.integral a z ns
    refine ⟨Point.some _ _ ns,?_⟩
    rw [eq]
    refine ⟨(fun e => by cases e),?_⟩
    change 2 * residue A z + D.a₁ * residue A a + D.a₃ ≠ 0
    rw [red,ha]
    exact good

end Q484.CrystalFull
