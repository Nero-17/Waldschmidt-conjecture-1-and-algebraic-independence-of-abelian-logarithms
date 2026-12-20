import Q484.MixedSlots.ThreeGridParamRate
import Q484.MixedSlots.ThreeGridVectorSeries
import Q484.MixedSlots.ThreeShiftPeriods
import Q484.MixedSlots.ThreeShiftInvariants
namespace Q484.ChartPhysical
open Q484.Crystal Q484.FourierCut Q484.JointCrystal Q484.MixedSlots Filter Topology MvPolynomial Matrix
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency true

theorem threeGridParamSeries {K L Vars : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [Fintype Vars]
    {N : ℕ} {E : Fin 3 → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (param : ∀ i, threeShiftParam d hi i)
    (y : Fin 6 → Fin N) (hn : ∀ i, threeShiftComplexPoint d e y i ≠ 0)
    (B : Matrix (Fin 6) (Fin 6) (MvPolynomial Vars K))
    (x : Vars → ℂ) (q : MvPolynomial (Vars ⊕ (Fin 3 × Fin 3)) K) :
    let P := threeShiftPeriods d hi
    let g := fun i => (E i).c₄ / 12 / 2
    let c := fun j => (gridPoint y j : ℂ)
    let a := threeGridVector (threeShiftPair d hi) (threeShiftArgument d e) (threeShiftArgumentSecond e P)
    let M := (threeShiftTangent e P * B.map (eval₂Hom (algebraMap K ℂ) x))ᵀ
    let W := threeGridParamField (Vars := Vars) (fun i => B (e.symm (i,0))) (fun i => B (e.symm (i,1))) g
    let f := fun z => eval (Sum.elim x (a z)) (MvPolynomial.map (algebraMap K ℂ) q)
    AnalyticAt ℂ f c ∧ ∀ᶠ w in 𝓝 (0 : Fin 6 → ℂ),
      HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) (a c)) x
        (threeGridTaylor W q k) * ∏ i, w i ^ k i) (f (c + ∑ i, w i • symbolDirections M i)) := by
  intro P g
  have hg (i : Fin 3) : algebraMap K ℂ (g i) = (threeShiftPair d hi i).g₂ / 2 := by
    let W : WeierstrassCurve ℂ := ((E i).baseChange L).baseChange ℂ
    rw [(threeShiftInvariants W (d i).exp _ (param i)).1]
    change algebraMap K ℂ ((E i).c₄ / 12 / 2) =
      (((E i).map (algebraMap K L)).map (algebraMap L ℂ)).c₄ / 12 / 2
    rw [WeierstrassCurve.map_c₄,WeierstrassCurve.map_c₄,← IsScalarTower.algebraMap_apply,
      map_div₀,map_div₀,map_ofNat,map_ofNat]
  intro c a M W f
  have hp := threeShiftPeriods_row d hi
  have hP := threeShiftPeriods_det d hi
  have hc (i : Fin 3) : threeShiftArgument d e i c ∉ (threeShiftPair d hi i).lattice := by
    intro h
    obtain ⟨m,n,he⟩ := (threeShiftPair d hi i).mem_lattice.mp h
    apply hn i
    rw [← threeShiftArgument_grid]
    apply ((d i).exactness _).mpr
    exact ⟨(m,n),(threeShiftLatticeLinear d i m n).trans he⟩
  have hΩ := threeShiftOmegaUnit e P hP
  exact threeGridExpansion W q x (symbolDirections M) c a
    (threeGridVectorAnalytic _ _ _ c hc)
    (threeGridParamRate _ _ _ M c hc (fun i => B (e.symm (i,0))) (fun i => B (e.symm (i,1))) g x
      (threeShiftDirection d e P hp hΩ (B.map (eval₂Hom (algebraMap K ℂ) x)))
      (threeShiftSecondDirection e P hΩ (B.map (eval₂Hom (algebraMap K ℂ) x))) hg)
#print axioms threeGridParamSeries
end
end Q484.ChartPhysical

