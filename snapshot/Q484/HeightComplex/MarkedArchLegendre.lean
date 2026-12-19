import Q484.HeightComplex.MarkedArchAddition
import Q484.HeightComplex.MarkedChartZeta
import Q484.HeightFull.TwistValue
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1700000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

namespace MarkedArchClassical
variable (data : MarkedArchClassical E e s c g₂)


/-- DLMF 23.2.14 with 23.2.12. Full periods are b = 2ω₁ and a = 2ω₃.
The orientation is the one in DLMF 23.2.1. -/
def classicalLegendreRelation : Prop :=
  ∀ P : FW.Periods, 0 < (P.a / P.b).im →
    FW.zeta P (P.b / 2) * (P.a / 2) - FW.zeta P (P.a / 2) * (P.b / 2) =
      Real.pi * Complex.I / 2

theorem chartQuasiShift (v : ℤ × ℤ) (z : ℂ) (hz : data.S z ≠ 0) :
    data.ζ (z + data.Λ v) = data.ζ z + data.quasi v := by
  obtain ⟨k,hk,hs⟩ := data.h.shift v
  have hn : data.S (z + data.Λ v) ≠ 0 := by
    rw [hs]; exact mul_ne_zero (mul_ne_zero hk (Complex.exp_ne_zero _)) hz
  have left := (data.disc.ds _ trivial hn).comp z ((hasDerivAt_id' z).add_const (data.Λ v))
  have right := ((((hasDerivAt_id' z).const_mul (data.quasi v)).cexp).const_mul k).mul
    (data.disc.ds z trivial hz)
  change HasDerivAt (fun x => data.S (x + data.Λ v)) _ z at left
  rw [show (fun x => data.S (x + data.Λ v)) = _ from funext hs] at left
  have e := left.unique right
  apply mul_right_cancel₀ hn
  rw [hs] at e ⊢
  linear_combination e

theorem chartHalfQuasi (classicalDeriv : classicalZetaDerivative)
    (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hx : ∀ z, data.S z ≠ 0 → data.X z = FW.wp data.periods z)
    (v : ℤ × ℤ) (hv : ∀ w : ℤ × ℤ, w+w ≠ v) :
    data.quasi v = 2 * FW.zeta data.periods (data.Λ v / 2) := by
  have hn : data.S (data.Λ v / 2) ≠ 0 := by
    intro h
    obtain ⟨w,hw⟩ := (data.exactness _).mp ((data.hz _).mp h)
    have he : data.Λ (w+w-v) = 0 := by rw [map_sub,map_add,hw]; ring
    rw [data.eq,FW.period] at he
    have hpair := data.periods.independent ((w+w-v).1 : ℝ) ((w+w-v).2 : ℝ)
      (by simpa only [Complex.ofReal_intCast] using he)
    apply hv w
    apply sub_eq_zero.mp
    apply Prod.ext
    · exact_mod_cast hpair.1
    · exact_mod_cast hpair.2
  have h := data.chartQuasiShift v _ (data.chartNeg _ hn)
  rw [show -(data.Λ v / 2) + data.Λ v = data.Λ v / 2 by ring,
      data.chartOddZeta _ hn,data.chartZetaEq classicalDeriv hζ hx _ hn] at h
  linear_combination -h

theorem chartOmega (leg : classicalLegendreRelation) (classicalDeriv : classicalZetaDerivative)
    (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hx : ∀ z, data.S z ≠ 0 → data.X z = FW.wp data.periods z)
    (horient : 0 < (data.periods.a / data.periods.b).im) :
    (twistPeriods data.Λ data.quasi).det = twistTau := by
  apply twistPeriods_det
  have ha : data.Λ (1,0) = data.periods.a := by rw [data.eq]; simp [FW.period]
  have hb : data.Λ (0,1) = data.periods.b := by rw [data.eq]; simp [FW.period]
  have h₁ := data.chartHalfQuasi classicalDeriv hζ hx (1,0) (by
    intro w e
    have h := congrArg Prod.fst e
    change w.1 + w.1 = 1 at h
    omega)
  have h₂ := data.chartHalfQuasi classicalDeriv hζ hx (0,1) (by
    intro w e
    have h := congrArg Prod.snd e
    change w.2 + w.2 = 1 at h
    omega)
  rw [h₁,h₂,ha,hb]
  linear_combination 4 * leg data.periods horient

#print axioms chartOmega
end MarkedArchClassical
end Q484.HeightFull
