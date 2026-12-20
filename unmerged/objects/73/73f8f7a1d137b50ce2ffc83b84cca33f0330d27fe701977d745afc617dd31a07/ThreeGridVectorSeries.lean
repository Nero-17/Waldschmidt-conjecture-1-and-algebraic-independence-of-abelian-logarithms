import Q484.MixedSlots.ThreeGridVectorRate
import Q484.MixedSlots.ThreeShiftSecond
namespace Q484.ChartPhysical
open Q484.Crystal Q484.FourierCut Q484.JointCrystal Q484.MixedSlots Filter Topology MvPolynomial Matrix
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency true

theorem threeGridVectorSeries {K L Vars : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ] [Fintype Vars]
    {N : ℕ} {E : Fin 3 → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (P : Fin 3 → Mat2 ℂ)
    (hp : ∀ i, P i 0 0 = (d i).Λ (1,0) ∧ P i 0 1 = (d i).Λ (0,1))
    (hP : ∀ i, (P i).det ≠ 0)
    (y : Fin 6 → Fin N) (hn : ∀ i, threeShiftComplexPoint d e y i ≠ 0)
    (B : Matrix (Fin 6) (Fin 6) K) (g : Fin 3 → K)
    (hg : ∀ i, algebraMap K ℂ (g i) = (threeShiftPair d hi i).g₂ / 2)
    (x : Vars → ℂ) (q : MvPolynomial (Vars ⊕ (Fin 3 × Fin 3)) K) :
    let c := fun j => (gridPoint y j : ℂ)
    let a := threeGridVector (threeShiftPair d hi) (threeShiftArgument d e) (threeShiftArgumentSecond e P)
    let M := (threeShiftTangent e P * B.map (algebraMap K ℂ))ᵀ
    let W := threeGridVectorField (Vars := Vars) (fun i => B (e.symm (i,0))) (fun i => B (e.symm (i,1))) g
    let f := fun z => eval (Sum.elim x (a z)) (MvPolynomial.map (algebraMap K ℂ) q)
    AnalyticAt ℂ f c ∧ ∀ᶠ w in 𝓝 (0 : Fin 6 → ℂ),
      HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) (a c)) x
        (threeGridTaylor W q k) * ∏ i, w i ^ k i) (f (c + ∑ i, w i • symbolDirections M i)) := by
  intro c a M W f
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
    (threeGridVectorRate _ _ _ M c hc (fun i => B (e.symm (i,0))) (fun i => B (e.symm (i,1))) g
      (threeShiftDirection d e P hp hΩ (B.map (algebraMap K ℂ)))
      (threeShiftSecondDirection e P hΩ (B.map (algebraMap K ℂ))) hg x)
#print axioms threeGridVectorSeries
end
end Q484.ChartPhysical
