import Q484.MixedSlots.FirstPeriodEta
open scoped PeriodPair

namespace Q484.MixedSlots
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.JointCrystal
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

theorem firstPeriodEtaWp (data : MarkedArchClassical E e s c g₂)
    {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    {W : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (W i) F)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (i : Fin 3)
    (hl : data.Λ = (d i).Λ)
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hx : ∀ z, data.S z ≠ 0 → data.X z = ℘[threeShiftPair d hi i] z) :
    ∃ quasiTower : ℤ × ℤ →+ ℂ, quasiTower = data.quasi ∧
      quasiTower (1,0) = threeShiftPeriods d hi i 1 0 ∧ quasiTower (0,1) = threeShiftPeriods d hi i 1 1 := by
  apply firstPeriodEta data d hi i hl
  intro z hz
  have cover (w : ℂ) : data.S w = 0 ↔ w ∈ Set.range (d i).Λ := by
    rw [← hl]
    exact (data.hz w).trans (data.exactness w)
  have hn : data.S z ≠ 0 := fun h => hz (((d i).exactness z).mpr ((cover z).mp h))
  have hcount : Set.Countable {w | data.S w = 0} :=
    (Set.countable_range (d i).Λ).mono (fun w hw => (cover w).mp hw)
  have ho : IsOpen {w | data.S w = 0}ᶜ :=
    (isClosed_eq data.h.diff.continuous continuous_const).isOpen_compl
  have he (w : ℂ) (hw : data.S w ≠ 0) :
      HasDerivAt (data.ζ - tracePeriodZeta (threeShiftPair d hi i)) 0 w := by
    have hm : w ∉ (threeShiftPair d hi i).lattice := by
      intro h
      apply hw
      apply (cover w).mpr
      rw [threeShiftPeriods_range d hi i]
      exact h
    simpa only [hx w hw,sub_self] using
      (hd w hw).sub (trace_period_zeta_deriv (threeShiftPair d hi i) w hm)
  obtain ⟨a,ha⟩ := ho.exists_is_const_of_deriv_eq_zero
    (hcount.isConnected_compl_of_one_lt_rank (by simp)).2
    (f := data.ζ - tracePeriodZeta (threeShiftPair d hi i))
    (fun w hw => (he w hw).differentiableAt.differentiableWithinAt)
    (fun {w} hw => (he w hw).deriv)
  have eq := (ha z hn).trans (ha (-z) (data.chartNeg z hn)).symm
  simp only [Pi.sub_apply,data.chartOddZeta z hn,trace_period_zeta_neg] at eq
  linear_combination eq / 2

#print axioms firstPeriodEtaWp
end Q484.MixedSlots
