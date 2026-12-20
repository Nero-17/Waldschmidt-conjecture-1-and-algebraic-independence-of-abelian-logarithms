import Q484.Crystal.ExceptionNeroFirstPeriodCMGraph
import Q484.Crystal.ExceptionNeroFirstPeriodCMRoot
import Q484.JointCrystal.Entry75CMActual22
namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.MixedSlots Q484.CrystalFull
open scoped PeriodPair
set_option maxHeartbeats 1800000
variable {K T : Type} [Field K] [Field T] [Algebra K T] [DecidableEq T] [Algebra T ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) T)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

def pairCMShortModelN6 (i : Fin 3) (u : ℂ) : Prop :=
  let L := threeShiftPair d hi i
  ∃ (W : WeierstrassCurve ℂ) (_ : W.IsElliptic)
    (exp : ℂ →+ W.toAffine.Point) (fc : AddMonoid.End W.toAffine.Point),
    Function.Surjective exp ∧ (∀ z, exp z = 0 ↔ z ∈ L.lattice) ∧
    (∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn) ∧
    (∀ x y (h : W.toAffine.Nonsingular x y),
      ∃ h', fc (.some x y h) = .some (u*x) y h') ∧
    ∃ y, W.toAffine.Nonsingular 1 y

theorem pairCMRotateActualN6 (i : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (model : pairCMShortModelN6 d hi i u) :
    ∀ z, (d i).exp z = 0 → (d i).exp (u*z) = 0 := by
  obtain ⟨W,ell,exp,fc,surj,ker,param,act,pt⟩ := model
  obtain ⟨rat,cube,nt⟩ := firstPeriodCMGraph W u hu fc act pt
  obtain ⟨f,hf⟩ := firstPeriodCMRational W exp (threeShiftPair d hi i)
    surj ker param u hu fc rat cube nt
  have eq (z : ℂ) : (d i).exp z = 0 ↔ exp z = 0 := by
    rw [(d i).exactness,ker]
    change z ∈ Set.range (d i).Λ ↔ z ∈ ((threeShiftPair d hi i).lattice : Set ℂ)
    rw [threeShiftPeriods_range d hi i]
  intro z hz
  apply (eq _).mpr
  rw [hf,(eq z).mp hz,map_zero]

#print axioms pairCMRotateActualN6
end Q484.Crystal.NeroFirstCopy
