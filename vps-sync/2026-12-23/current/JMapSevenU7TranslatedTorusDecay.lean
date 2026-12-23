import Q484.FourierCut.Decay

open MeasureTheory UnitAddTorus AddCircle Q484.Arch Filter Topology
namespace Q484.FourierCut
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

private theorem u7MonomialAdd (u : Fin d → ℤ) (x b : UnitAddTorus (Fin d)) :
    mFourier u (x + b) = mFourier u x * mFourier u b := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem u7TranslatedTorusCoeff (g : UnitAddTorus (Fin d) → ℂ)
    (b : UnitAddTorus (Fin d)) (u : Fin d → ℤ) :
    mFourierCoeff (fun x => g (x + b)) u = mFourierCoeff g u * mFourier u b := by
  let H := fun x : UnitAddTorus (Fin d) => mFourier (-u) x * g x
  have cancel : mFourier (-u) b * mFourier u b = 1 := by
    rw [← mFourier_add, neg_add_cancel, mFourier_zero, ContinuousMap.one_apply]
  calc
    mFourierCoeff (fun x => g (x + b)) u =
        ∫ x : UnitAddTorus (Fin d), H (x + b) * mFourier u b := by
      unfold mFourierCoeff
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change mFourier (-u) x * g (x + b) = (mFourier (-u) (x + b) * g (x + b)) * mFourier u b
      rw [u7MonomialAdd, mul_right_comm (mFourier (-u) x * mFourier (-u) b),
        mul_assoc (mFourier (-u) x), cancel, mul_one]
    _ = mFourierCoeff g u * mFourier u b := by
      rw [integral_mul_const, integral_add_right_eq_self H b]
      rfl

theorem u7TranslatedTorusDecay {q : ℕ} {eta r B : ℝ}
    (hr : 0 < r) (heta : 0 < eta) (hB : 0 ≤ B)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) (hFb : ∀ y, ‖F y‖ ≤ 1)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : Continuous g) (hgb : ∀ x, ‖g x‖ ≤ B)
    (hloc : ∀ (x : UnitAddTorus (Fin d)) (i : Fin d) (t : ℝ),
      ∃ (y : Fin d → ℝ) (G : ℂ → ℂ),
        DiffContOnCl ℂ G (Metric.ball (t : ℂ) eta) ∧
        (∀ z ∈ Metric.sphere (t : ℂ) eta, ‖G z‖ ≤ B) ∧
        axisLine g x i =ᶠ[𝓝 t] (fun s : ℝ => G s) *
          (fun s : ℝ => axesAvg r q (List.finRange d) F (y + Pi.single i s))) :
    ∀ (b : UnitAddTorus (Fin d)) (u : Fin d → ℤ),
      mFourierCoeff (fun x => g (x + b)) u = mFourierCoeff g u * mFourier u b ∧
      ‖mFourierCoeff (fun x => g (x + b)) u‖ = ‖mFourierCoeff g u‖ ∧
      ‖mFourierCoeff (fun x => g (x + b)) 0‖ ≤ B ∧
      (u ≠ 0 → ‖mFourierCoeff (fun x => g (x + b)) u‖ ≤
        B * min 1 ((((q : ℝ) / eta + 1 / r) / (shellRadius u : ℝ)) ^ q)) := by
  intro b u
  have phase := u7TranslatedTorusCoeff g b u
  have same : ‖mFourierCoeff (fun x => g (x + b)) u‖ = ‖mFourierCoeff g u‖ := by
    rw [phase,norm_mul]
    simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
      Circle.norm_coe, Finset.prod_const_one, mul_one]
  refine ⟨phase,same,norm_mFourierCoeff_le (f := fun x => g (x + b))
    (fun x => hgb (x + b)) 0,?_⟩
  intro hu
  have pos : 0 < shellRadius u := by
    by_contra! hz
    apply hu
    funext i
    have hi : (u i).natAbs ≤ shellRadius u :=
      Finset.le_sup (f := fun k => (u k).natAbs) (Finset.mem_univ i)
    change u i = 0
    omega
  rw [same,mul_min_of_nonneg _ _ hB,mul_one]
  exact le_min (norm_mFourierCoeff_le hgb u) (torus_decay hr heta hB hF hFb hg hloc u pos)

#print axioms u7TranslatedTorusCoeff
#print axioms u7TranslatedTorusDecay
end
end Q484.FourierCut
