import Q484.HeightComplex.MarkedChartDeriv
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)

/-- DLMF 23.2.4, 23.2.5, 23.2.7 in the lattice generators P.a, P.b.
https://dlmf.nist.gov/23.2.E7 -/
def classicalZetaDerivative : Prop :=
  ∀ (P : FW.Periods) (z : ℂ), (∀ k, z ≠ FW.period P k) →
    HasDerivAt (FW.zeta P) (-FW.wp P z) z

theorem fwOdd (P : FW.Periods) (z : ℂ) : FW.zeta P (-z) = -FW.zeta P z := by
  unfold FW.zeta
  rw [neg_add,← tsum_neg]
  congr 1
  · simp
  · rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    apply tsum_congr
    intro k
    simp only [Equiv.neg_apply,neg_eq_zero]
    split
    · simp
    · have h : FW.period P (-k) = -FW.period P k := by simp [FW.period]; ring
      rw [h,show -z - -FW.period P k = -(z - FW.period P k) by ring]
      simp only [neg_sq,div_neg_eq_neg_div,neg_div]
      ring

theorem chartZetaEq (classicalDeriv : classicalZetaDerivative)
    (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hx : ∀ z, data.S z ≠ 0 → data.X z = FW.wp data.periods z)
    (z : ℂ) (hz : data.S z ≠ 0) : data.ζ z = FW.zeta data.periods z := by
  have cover (w : ℂ) : data.S w = 0 ↔ w ∈ Set.range data.Λ :=
    (data.hz w).trans (data.exactness w)
  have hcount : Set.Countable {w | data.S w = 0} :=
    (Set.countable_range data.Λ).mono (fun w hw => (cover w).mp hw)
  have ho : IsOpen {w | data.S w = 0}ᶜ :=
    (isClosed_eq data.h.diff.continuous continuous_const).isOpen_compl
  have hd (w : ℂ) (hw : data.S w ≠ 0) :
      HasDerivAt (data.ζ - FW.zeta data.periods) 0 w := by
    have ha := classicalDeriv data.periods w (fun k he =>
      hw ((cover w).mpr ⟨k,(data.eq k).trans he.symm⟩))
    simpa only [hx w hw,sub_self] using (hζ w hw).sub ha
  obtain ⟨a,ha⟩ := ho.exists_is_const_of_deriv_eq_zero
    (hcount.isConnected_compl_of_one_lt_rank (by simp)).2
    (f := data.ζ - FW.zeta data.periods)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun {w} hw => (hd w hw).deriv)
  have hn : data.S (-z) ≠ 0 := by rw [data.disc.odd z trivial]; exact neg_ne_zero.mpr hz
  have odd : data.ζ (-z) = -data.ζ z := by
    have e := ((data.disc.ds (-z) trivial hn).comp z (hasDerivAt_id' z).neg).unique
      ((data.disc.ds z trivial hz).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => data.disc.odd w trivial))
    rw [data.disc.odd z trivial] at e
    apply mul_right_cancel₀ hz
    linear_combination e
  have eq := (ha z hz).trans (ha (-z) hn).symm
  simp only [Pi.sub_apply,odd,fwOdd] at eq
  linear_combination eq / 2
#print axioms chartZetaEq
end Q484.HeightFull.MarkedArchClassical
