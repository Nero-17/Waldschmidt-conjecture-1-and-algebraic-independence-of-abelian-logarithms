import Q484.MixedSlots.ThreeShiftCoords
import Q484.JointCrystal.Entry75LocalCoords

namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal Q484.FourierCut
open scoped PeriodPair Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)

def threeShiftArgument (i : Fin 3) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := z (e.symm (i,0)) * (d i).Λ (1,0) + z (e.symm (i,1)) * (d i).Λ (0,1)
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def threeShiftEval (z : Fin 6 → ℂ) (a : Fin 3 × Bool) : ℂ :=
  affineCoords _ ((d a.1).exp (threeShiftArgument d e a.1 z)) a.2

theorem threeShiftLatticeLinear (i : Fin 3) (a b : ℤ) :
    (d i).Λ (a,b) = (a : ℂ) * (d i).Λ (1,0) + (b : ℂ) * (d i).Λ (0,1) := by
  have hs : (a,b) = a • ((1,0) : ℤ × ℤ) + b • ((0,1) : ℤ × ℤ) := by
    ext <;> simp
  rw [hs,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]

theorem threeShiftArgument_grid (x : Fin 6 → Fin N) (i : Fin 3) :
    (d i).exp (threeShiftArgument d e i (fun j => (gridPoint x j : ℂ))) =
      threeShiftComplexPoint d e x i := by
  unfold threeShiftComplexPoint
  apply congrArg (d i).exp
  change (gridPoint x (e.symm (i,0)) : ℂ) * (d i).Λ (1,0) +
    (gridPoint x (e.symm (i,1)) : ℂ) * (d i).Λ (0,1) = _
  rw [threeShiftLatticeLinear d i (x (e.symm (i,0))).val (x (e.symm (i,1))).val,Rat.smul_def]
  unfold gridPoint
  push_cast
  ring

theorem threeShiftEval_grid (x : Fin 6 → Fin N) (a : Fin 3 × Bool) :
    threeShiftEval d e (fun j => (gridPoint x j : ℂ)) a = threeShiftComplexCoords d e x a := by
  unfold threeShiftEval threeShiftComplexCoords
  rw [threeShiftArgument_grid]

variable (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

def threeShiftPair (i : Fin 3) : PeriodPair :=
  ⟨(d i).Λ (1,0),(d i).Λ (0,1),hi i⟩

def threeShiftParam (i : Fin 3) : Prop :=
  let W : WeierstrassCurve ℂ := ((E i).baseChange L).baseChange ℂ
  let pp := threeShiftPair d hi i
  ∀ v ∉ pp.lattice,
    let x := ℘[pp] v - W.b₂ / 12
    let y := (℘'[pp] v - W.a₁*x - W.a₃) / 2
    ∃ hn : W.toAffine.Nonsingular x y, (d i).exp v = .some x y hn

theorem threeShiftLocal (param : ∀ i, threeShiftParam d hi i) (x : Fin 6 → Fin N)
    (hn : ∀ i, threeShiftComplexPoint d e x i ≠ 0) (a : Fin 3 × Bool) :
    AnalyticAt ℂ (fun z => threeShiftEval d e z a) (fun j => (gridPoint x j : ℂ)) := by
  let W : WeierstrassCurve ℂ := ((E a.1).baseChange L).baseChange ℂ
  let pp := threeShiftPair d hi a.1
  let f := threeShiftArgument d e a.1
  let c := fun j => (gridPoint x j : ℂ)
  have hz : f c ∉ pp.lattice := by
    intro h
    obtain ⟨m,n,he⟩ := pp.mem_lattice.mp h
    apply hn a.1
    rw [← threeShiftArgument_grid]
    apply ((d a.1).exactness _).mpr
    exact ⟨(m,n),(threeShiftLatticeLinear d a.1 m n).trans he⟩
  have hd : DifferentiableOn ℂ (fun w => affineCoords W.toAffine ((d a.1).exp w) a.2)
      (pp.lattice : Set ℂ)ᶜ := by
    intro w hw
    exact ((entry75LocalCoords W (d a.1).exp pp (param a.1) w hw).2.1 a.2).differentiableWithinAt
  have hf : AnalyticAt ℂ f c :=
    (show (Fin 6 → ℂ) →L[ℂ] ℂ from ⟨f,f.continuous_of_finiteDimensional⟩).analyticAt c
  exact (hd.analyticAt (pp.isClosed_lattice.isOpen_compl.mem_nhds hz)).comp hf

#print axioms threeShiftEval_grid
#print axioms threeShiftLocal
end
end Q484.MixedSlots
