import Q484.Crystal.ExceptionNeroFirstManyPhysical
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal
set_option maxHeartbeats 1800000

theorem firstQuaternionBasis {F K D : Type} [Field F] [Field K] [CharZero K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (ρ : D →ₐ[ℚ] Frame K) (ζ j : D)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (w : F) (hw : w^2 = -3) (σ : F →+* K)
    (diag : ρ (2*ζ+1) = !![σ w,0;0,-σ w])
    (dim : Module.finrank ℚ D = 4) :
    ∀ x : D, ∃ p q r s : ℚ, x = p • (1:D) + q • (2*ζ+1) + r • j + s • ((2*ζ+1)*j) := by
  have sq : (σ w)^2 = -3 := by rw [← map_pow, hw, map_neg, map_ofNat]
  have ne : σ w ≠ -σ w := by
    intro he
    have hz0 : σ w = 0 := by linear_combination he / 2
    rw [hz0] at sq
    norm_num at sq
  obtain ⟨_,anti,jsq⟩ := exceptionSpecialOriginN6 ζ j hζ hj hs
  obtain ⟨a,ha,swap,_⟩ := exceptionTwoReferenceN6 ρ (2*ζ+1) j
    ((pow_two j).symm.trans jsq) anti _ ne diag
  let v : Fin 4 → D := ![1,2*ζ+1,j,(2*ζ+1)*j]
  have separate (p q : ℚ) (h : (p:K) + q * σ w = 0) (g : (p:K) + q * -σ w = 0) :
      p = 0 ∧ q = 0 := by
    have hq : (q:K) * (σ w - -σ w) = 0 := by rw [mul_sub]; linear_combination h - g
    have z := (mul_eq_zero.mp hq).resolve_right (sub_ne_zero.mpr ne)
    rw [z,zero_mul,add_zero] at h
    exact ⟨by exact_mod_cast h, by exact_mod_cast z⟩
  have li : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have h := congrArg ρ hc
    simp only [Fin.sum_univ_succ,v,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
    rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_one,
      map_mul ρ (2*ζ+1) j,diag,swap,map_zero] at h
    have h00 := congrArg (fun M : Frame K => M 0 0) h
    have h11 := congrArg (fun M : Frame K => M 1 1) h
    have h01 := congrArg (fun M : Frame K => M 0 1) h
    have h10 := congrArg (fun M : Frame K => M 1 0) h
    simp [Matrix.mul_apply,Fin.sum_univ_two,Rat.smul_def] at h00 h11 h01 h10
    obtain ⟨h0,h1⟩ := separate (c 0) (c 1) h00 (by simpa using h11)
    have e : (c 2:K) + c 3 * σ w = 0 := by
      apply (mul_eq_zero.mp (show ((c 2:K) + c 3 * σ w) * a^2 = 0 by
        linear_combination h01)).resolve_right (pow_ne_zero 2 ha)
    have f : (c 2:K) + c 3 * -σ w = 0 := by
      apply (mul_eq_zero.mp (show ((c 2:K) + c 3 * -σ w) * (a^2)⁻¹ = 0 by
        simpa only [inv_pow] using (show ((c 2:K) + c 3 * -σ w) * (a⁻¹)^2 = 0 by
          linear_combination -h10))).resolve_right (inv_ne_zero (pow_ne_zero 2 ha))
    obtain ⟨h2,h3⟩ := separate (c 2) (c 3) e f
    intro i
    fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [dim])
  intro x
  refine ⟨b.repr x 0,b.repr x 1,b.repr x 2,b.repr x 3,?_⟩
  have hx := b.sum_repr x
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hx
  rw [add_assoc,add_assoc]
  have bv : ⇑b = v := by simp [b]
  simp only [bv] at hx
  exact hx.symm

#print axioms firstQuaternionBasis
end Q484.Crystal.NeroFirstCopy

