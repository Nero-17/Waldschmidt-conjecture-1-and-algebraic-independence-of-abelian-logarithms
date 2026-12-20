import Q484.HeightFull.MarkedUnitPivotParam
import Q484.HeightFull.MarkedUnitGoodDense
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Height Filter Topology
open scoped CategoryTheory.MonObj Classical
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K)

theorem markedPivotShift (y : A.pointsOver ℂ) (X Y : ℂ) (hn : Y ≠ 0)
    (mem : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : pivotRatios e 2 y mem = ![X,Y / 2,1]) :
    ∃ h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios e 1 y h = ![2 * X / Y,1,2 / Y] := by
  let c := chosenChart e y
  have eq (a : Fin 3) (h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K a) (j : Fin 3) :
      c.coord j = c.coord a * pivotRatios e a y h j := by
    rw [pivotRatios,chartEval]
    exact c.normed.chart a h j
  have n₂ := (c.normed.mem 2).mpr mem
  have f := eq 2 mem 1
  rw [coords] at f
  change c.coord 1 = c.coord 2 * (Y / 2) at f
  have n₁ : c.coord 1 ≠ 0 := f.symm ▸ mul_ne_zero n₂ (div_ne_zero hn (by norm_num))
  have h := (c.normed.mem 1).mp n₁
  refine ⟨h,?_⟩
  funext j
  apply mul_left_cancel₀ n₁
  rw [← eq 1 h j,eq 2 mem j,coords,f]
  fin_cases j <;> simp <;> field_simp

theorem markedPivotNear {lattice quasi : ℤ × ℤ →+ ℂ} {S X Y : ℂ → ℂ} (h : SigmaPeriods S lattice quasi)
    (u : ℂ →+ A.pointsOver ℂ)
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1]) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ k : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (u t) k = ![2 * X t / Y t,1,2 / Y t] := by
  have n : ∀ᶠ z in 𝓝[≠] (0 : ℂ), S z ≠ 0 := by
    apply (h.diff.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro e
    have he : S =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := e
    have a := he.deriv_eq
    simp [h.one] at a
  filter_upwards [n] with z hz hy
  exact markedPivotShift e _ _ _ hy (mem z hz) (coords z hz)
theorem markedLatticeZero {lattice quasi : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ}
    (h : SigmaPeriods S lattice quasi) (u : ℂ →+ A.pointsOver ℂ)
    (zeros : ∀ z, S z = 0 ↔ u z = 0) (a : ℤ × ℤ) : u (lattice a) = 0 := by
  apply (zeros _).mp
  obtain ⟨_,_,shift⟩ := h.shift a
  have e₀ := shift 0
  rwa [zero_add,h.zero,mul_zero] at e₀
#print axioms markedLatticeZero
#print axioms markedPivotNear
end Q484.HeightFull




