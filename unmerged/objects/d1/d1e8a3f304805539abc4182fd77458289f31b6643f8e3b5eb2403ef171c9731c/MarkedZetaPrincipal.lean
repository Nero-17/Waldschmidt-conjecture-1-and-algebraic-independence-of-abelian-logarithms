import Q484.HeightComplex.MarkedChartZeta
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height Filter Topology
open scoped CategoryTheory.MonObj Classical
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)

theorem residue_logDeriv {S : ℂ → ℂ} (h : Differentiable ℂ S) (x : ℂ)
    (hx : S x = 0) (hn : deriv S x ≠ 0) (Z : ℂ → ℂ)
    (eq : ∀ t, S t ≠ 0 → deriv S t / S t = Z t) :
    Tendsto (fun t => (t - x) * Z t) (𝓝[≠] x) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp (h x).hasDerivAt
  have hd : Tendsto (deriv S) (𝓝[≠] x) (𝓝 (deriv S x)) :=
    h.deriv.continuous.continuousAt.continuousWithinAt
  have lim := hd.div hs hn
  rw [div_self hn] at lim
  apply lim.congr'
  filter_upwards [hs.eventually_ne hn] with t ht
  have nz : S t ≠ 0 := fun e => ht (by simp [slope_def_field,hx,e])
  rw [Pi.div_apply,← eq t nz,slope_def_field,hx,sub_zero,div_div_eq_mul_div]
  ring

theorem markedZetaPrincipal (classicalDeriv : classicalZetaDerivative)
    (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hx : ∀ z, data.S z ≠ 0 → data.X z = FW.wp data.periods z) (k : ℤ × ℤ) :
    Tendsto (fun t => (t - FW.period data.periods k) * FW.zeta data.periods t)
      (𝓝[≠] (FW.period data.periods k)) (𝓝 1) := by
  have hz := (data.hz _).mpr ((data.exactness _).mpr ⟨k,data.eq k⟩)
  exact residue_logDeriv data.h.diff _ hz (data.h.simple _ hz) _
    (fun t ht => (data.chartLog t ht).trans (data.chartZetaEq classicalDeriv hζ hx t ht))
#print axioms markedZetaPrincipal
end Q484.HeightFull.MarkedArchClassical
