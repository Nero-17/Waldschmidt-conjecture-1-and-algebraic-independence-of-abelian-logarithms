import Q484.Katz.ModelEleven
/-!
Q484 §7.6. London planning began 2026-12-17 01:31:02.
The integral lift uses the unit inverse of 4. Prove the mapped coefficients
once for field targets, then specialize to the residue and generic fibres.
This avoids division inside the local ring and two full discriminant expansions.
Use the existing integral coefficient reductions and CountEleven certificate.
The finite point bijection is an independent module. The trace calculation
uses two evaluations of the determinant polynomial in dimension two, with
ring normalization restricted to its scalar entries. Validate the fibres,
unit discriminant and determinant lemma separately before combining the
point count in the final VPS check.
-/

namespace Q484.Katz.ModelData
noncomputable section
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1500000

def entry76Integral (z : ℤ_[11]) : WeierstrassCurve ℤ_[11] :=
  ⟨0,0,0,-integralG₂ z * (4 : ℤ_[11]).inv,-integralG₃ z * (4 : ℤ_[11]).inv⟩

theorem entry76_map (z : ℤ_[11]) {K : Type} [Field K] (f : ℤ_[11] →+* K)
    (h : (4 : K) ≠ 0) :
    (entry76Integral z).map f =
      ⟨0,0,0,-f (integralG₂ z) / 4,-f (integralG₃ z) / 4⟩ := by
  have hu : IsUnit (4 : ℤ_[11]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_ofNat]
    decide
  have hi : f (4 : ℤ_[11]).inv = (4 : K)⁻¹ := by
    have e := congrArg f (PadicInt.inv_mul (PadicInt.isUnit_iff.mp hu))
    rw [map_mul,map_ofNat,map_one] at e
    exact mul_right_cancel₀ h (e.trans (inv_mul_cancel₀ h).symm)
  simp only [entry76Integral,WeierstrassCurve.map,map_zero,map_mul,map_neg,hi,div_eq_mul_inv]

theorem entry76_special (z : ℤ_[11]) :
    (entry76Integral z).map PadicInt.toZMod =
      ⟨0,0,0,-(9 : ZMod 11)/4,-(3 : ZMod 11)/4⟩ := by
  rw [entry76_map z _ (by decide),integralG₂_mod,integralG₃_mod]

theorem entry76_rational (z : ℤ_[11]) :
    (entry76Integral z).map (algebraMap ℤ_[11] ℚ_[11]) =
      shortCurve (7 + 11 * (z : ℚ_[11])) := by
  rw [entry76_map z _ (by norm_num)]
  change (⟨0,0,0,-(integralG₂ z : ℚ_[11])/4,-(integralG₃ z : ℚ_[11])/4⟩ :
    WeierstrassCurve ℚ_[11]) = _
  rw [integralG₂_coe,integralG₃_coe]
  rfl

theorem entry76_good (z : ℤ_[11]) : IsUnit (entry76Integral z).Δ := by
  have e : (entry76Integral z).Δ = integralDisc z := by
    apply IsFractionRing.injective ℤ_[11] ℚ_[11]
    rw [← WeierstrassCurve.map_Δ,entry76_rational,shortCurve_delta]
    exact (integralDisc_coe z).symm
  rw [e]
  exact integralDisc_isUnit z

theorem entry76_generic (z : ℤ_[11]) :
    ((entry76Integral z).map (algebraMap ℤ_[11] ℚ_[11])).map
      (algebraMap ℚ_[11] (PadicComplex 11)) = elevenCurve z := by
  rw [entry76_rational]
  simp only [elevenCurve,shortCurve,shortG₂,shortG₃,WeierstrassCurve.map,
    map_zero,map_neg,map_div₀,map_ofNat,map_mul,map_sub]

theorem entry76_characteristic {K : Type} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (a q : K)
    (h : ∀ t : K, (t • (1 : Matrix (Fin 2) (Fin 2) K) - M).det = t^2 - a*t + q) :
    M.det = q ∧ M.trace = a := by
  have hz := h 0
  have ho := h 1
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two] at hz ho ⊢
  exact ⟨by linear_combination hz,by linear_combination hz - ho⟩

variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

/-- External crystalline Frobenius formula, Mohajer, arXiv:2611.25399v1,
p. 35, proof of Proposition 10.6, with residue field of order 11. -/
def goodReductionTrace11 : Prop := ∀ W : WeierstrassCurve ℤ_[11], IsUnit W.Δ →
    let M := G.frobenius ((W.map (algebraMap ℤ_[11] ℚ_[11])).map
      (algebraMap ℚ_[11] (PadicComplex 11)))
    ∀ t : PadicComplex 11, (t • (1 : Matrix (Fin 2) (Fin 2) (PadicComplex 11)) - M).det =
      t^2 - (((11 + 1 - (Nat.card (W.map PadicInt.toZMod).toAffine.Point : ℤ)) : ℤ) :
        PadicComplex 11) * t + 11

#print axioms entry76_special
#print axioms entry76_generic
#print axioms entry76_good
#print axioms entry76_characteristic
end
end Q484.Katz.ModelData
