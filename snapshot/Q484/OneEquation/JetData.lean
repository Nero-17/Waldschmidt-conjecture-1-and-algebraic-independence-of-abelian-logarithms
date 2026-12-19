import Q484.OneEquation.JetGeometry
namespace Q484.OneEquation
open Q484.General Q484.Mixed Q484.Readout Q484.Main Q484.Criterion MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem jet_data {k d₀ : ℕ} (index : Fin d₀ ≃ Letter ι)
    (ω : ℂ) (hω : ω ≠ 0) (U : Matrix ι ι ℂ) (hU : IsUnit U.det) (u₀ : ι → ℂ)
    {Cp : Type} [Field Cp] [CharZero Cp]
    (f : MvPolynomial ι ℚ) (hf : f ≠ 0) (r₀ : ℕ) (hpow : f.totalDegree ≤ r₀)
    (length : k+1 = Fintype.card ι * r₀)
    (σ : K →ₐ[ℚ] Cp) (point₀ : ι → Cp) (zero : aeval point₀ f = 0) :
    let h := periodVector ω U u₀ ∘ index
    let e := index.symm (.inl ())
    let K₀ := liftedJet K index
    let e₀ := (algebraMap ℚ K) ∘ jetDirection ι ℚ ∘ index
    let D := (periodDiagonal ω U).submatrix index index
    let g := MvPolynomial.map (algebraMap ℚ K) f
    h e ≠ 0 ∧ g ≠ 0 ∧ eval₂Hom σ.toRingHom point₀ g = 0 ∧
    LinearIndependent ℂ ![direction K₀ e₀ (algebraMap K ℂ) D 0,
      direction K₀ e₀ (algebraMap K ℂ) D 1] ∧
    ∃ (C : ℕ) (c : (Fin (k+1) → Fin d₀) → ℚ),
    (∀ z, ∃ u : ι → ℂ, direction K₀ e₀ (algebraMap K ℂ) D z =
      ((shearFin index).map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ (C:ℝ)*(1+‖z‖)^C) ∧
    ∀ z, continuousRationalFunctional ℂ c
      (polynomialSample (k+1) K₀ e₀ (algebraMap K ℂ) D z) =
      U.det ^ r₀ * eval₂Hom (algebraMap K ℂ) z g := by
  intro h e K₀ e₀ D g
  have he : h e ≠ 0 := by
    simpa only [h,e,Function.comp_apply,Equiv.apply_symm_apply] using
      (show periodVector ω U u₀ (.inl ()) ≠ 0 from hω)
  obtain ⟨C,_,growth⟩ := periodVector_orbit_growth ω hω U u₀
  have orbit : ∀ z, ∃ u : ι → ℂ, direction K₀ e₀ (algebraMap K ℂ) D z =
      ((shearFin index).map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ (C:ℝ)*(1+‖z‖)^C := by
    intro z
    obtain ⟨u,hu,hbound⟩ := growth z
    refine ⟨u,?_,hbound⟩
    unfold K₀ e₀ D h
    rw [liftedJet_direction, shearFin_mulVec, hu]
  obtain ⟨c,hc⟩ := sample_readout_fin index f r₀ hpow ω U length
  have hg : g ≠ 0 := by
    intro eq
    exact hf (MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
      (eq.trans (map_zero _).symm))
  have read : ∀ z, continuousRationalFunctional ℂ c
      (polynomialSample (k+1) K₀ e₀ (algebraMap K ℂ) D z) =
      U.det ^ r₀ * eval₂Hom (algebraMap K ℂ) z g := by
    intro z
    change continuousRationalFunctional ℂ c (pureCoordinates (k+1)
      (direction K₀ e₀ (algebraMap K ℂ) D z)) = _
    unfold K₀ e₀ D g
    rw [liftedJet_direction, eval₂_lift_rat]
    exact hc z
  have hi : LinearIndependent ℂ ![direction K₀ e₀ (algebraMap K ℂ) D 0,
      direction K₀ e₀ (algebraMap K ℂ) D 1] := by
    unfold K₀ e₀ D
    rw [liftedJet_direction, liftedJet_direction]
    exact period_pair_fin index hω hU zero_ne_one
  have hz : eval₂Hom σ.toRingHom point₀ g = 0 := by
    have hh : ∀ q : MvPolynomial ι ℚ,
        eval₂Hom σ.toRingHom point₀ (MvPolynomial.map (algebraMap ℚ K) q) = aeval point₀ q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp only [map_add,hf,hg]
      | mul_X f i hf => simp only [map_mul,MvPolynomial.map_X,eval₂Hom_X',aeval_X,hf]
    exact (hh f).trans zero
  exact ⟨he,hg,hz,hi,C,c,orbit,read⟩

#print axioms jet_data
end Q484.OneEquation
