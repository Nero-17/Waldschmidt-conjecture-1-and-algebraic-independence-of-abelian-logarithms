import Q484.Crystal.PairCMRotateActualN6
import Q484.JointCrystal.Entry75CMEnd23
namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.MixedSlots Q484.CrystalFull
open scoped PeriodPair
set_option maxHeartbeats 1800000
variable {K T : Type} [Field K] [Field T] [Algebra K T] [DecidableEq T] [Algebra T ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) T)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

def pairCMShortEquationN6 (i : Fin 3) (u : ℂ) : Prop :=
  let L := threeShiftPair d hi i
  ∃ (W : WeierstrassCurve ℂ) (_ : W.IsElliptic)
    (exp : ℂ →+ W.toAffine.Point) , W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₄ = 0 ∧
    Function.Surjective exp ∧ (∀ z, exp z = 0 ↔ z ∈ L.lattice) ∧
    (∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn) 

theorem pairCMShortEquationN6.model (i : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (eqn : pairCMShortEquationN6 d hi i u) : pairCMShortModelN6 d hi i u := by
  obtain ⟨W,ell,exp,h₁,h₂,h₄,surj,ker,param⟩ := eqn
  obtain ⟨fc,act⟩ := entry75CMEnd23 W h₁ h₂ h₄ u hu
  exact ⟨W,ell,exp,fc,surj,ker,param,act⟩

theorem pairCMShortEquationN6.rotate (i : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (eqn : pairCMShortEquationN6 d hi i u) :
    ∀ z, (d i).exp z = 0 → (d i).exp (u*z) = 0 :=
  pairCMRotateActualN6 d hi i u hu (pairCMShortEquationN6.model d hi i u hu eqn)

#print axioms pairCMShortEquationN6.rotate
end Q484.Crystal.NeroFirstCopy
