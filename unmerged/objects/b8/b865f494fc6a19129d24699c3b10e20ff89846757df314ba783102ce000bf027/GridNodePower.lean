import Q484.QuantFull.GridJetSize
import Q484.QuantFull.MovingInverse
import Q484.MixedFull.NodePower
import Q484.MixedFull.JetFin

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Quant Q484.Stopping Q484.Mixed MvPolynomial Filter
open scoped Matrix Classical
set_option maxHeartbeats 4000000
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u d : ℕ} {E : ℝ} {z : ι → K}

theorem gridNodePower (seq : QuantitativeInput r u E z) (e : Fin d ≃ Letter ι)
    {τ : ℂ} {U : Matrix ι ι ℂ} (hτ : τ ≠ 0) (hu : U.det ≠ 0) (bound : ℕ) :
    let k := Fintype.card ι * r
    ∃ power : ℕ, ∀ᶠ m : ℕ in atTop, ∀ n, coeffHeight (seq.f n) ≤ (m:ℝ) →
    ∀ (L : Type) [Field L] [CharZero L] [Algebra L ℂ] (x : ι → ℤ),
      (∀ a, (x a).natAbs ≤ m^bound) →
      let M := fun _ : Fin k =>
        ((periodDiagonal τ U * jetMatrix (fun a => (x a : ℂ))).submatrix e e)ᵀ
      ∃ V : Fin k → Matrix (Fin d) (Fin d) ℂ,
        (∀ t, V t * M t = 1) ∧
        (∀ j, ‖algebraMap L ℂ (eval (fun a => (x a : L)) (gridJets L seq n e j))‖ ≤ (m:ℝ)^power) ∧
        (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧ (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) := by
  intro k
  have hD : ((periodDiagonal τ U).submatrix e e).det ≠ 0 := by
    obtain ⟨V,_,hv,_⟩ := movingInverse e hτ hu 0
    have he := congrArg Matrix.det hv
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
      Matrix.det_mul, jetMatrix_det, mul_one, Matrix.det_one] at he
    rw [Matrix.det_submatrix_equiv_self]
    exact right_ne_zero_of_mul_eq_one he
  obtain ⟨a,ha⟩ := divisionNodePower (k := k) (fun _ => 0) (jetFin e)
    ((periodDiagonal τ U).submatrix e e) hD (jetFin_det e (algebraMap ℚ ℂ)) bound
  obtain ⟨b,hb⟩ := gridJetSize (d := d) seq bound
  refine ⟨max a b, ?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with m hM hh hm
  intro n hH L _ _ _ x hx M
  have h := hM x hx
  simp only [jetFin_eval, Matrix.submatrix_mul_equiv] at h
  obtain ⟨V,hV,_,hi,hj⟩ := h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨V,hV,?_,fun t i j => (hi t i j).trans (pow_le_pow_right₀ hm' (le_max_left _ _)),
    fun t i j => (hj t i j).trans (pow_le_pow_right₀ hm' (le_max_left _ _))⟩
  intro j
  have he := hh n hH L L e (algebraMap L ℂ) x hx j
  have hid : algebraMap L L = RingHom.id L := rfl
  rw [hid, MvPolynomial.map_id] at he
  exact he.trans (pow_le_pow_right₀ hm' (le_max_right _ _))

end Q484.QuantTheta
