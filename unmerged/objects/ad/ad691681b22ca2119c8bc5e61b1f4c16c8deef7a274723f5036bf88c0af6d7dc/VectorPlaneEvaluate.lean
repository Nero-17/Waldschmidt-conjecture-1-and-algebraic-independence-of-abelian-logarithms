import Q484.HeightFull.VectorProjectiveInfinity
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.AddChange
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000

private theorem vectorPlaneCalc (X Y a b : ℂ) (ny : Y ≠ 0)
    (hc : (Y/2)^2 = X^3 + a*X + b) :
    let s := -(2*X/Y)
    let w := -(2/Y)
    w * (1-a*s*w-b*w^2) = s^3 := by
  dsimp
  field_simp
  linear_combination -4 * hc

theorem vectorPlaneEvaluate {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (u : ℂ →+ A.pointsOver ℂ)
    (onto : Function.Surjective u) (L : Set ℂ) (ker : ∀ z ∈ L, u z = 0)
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (X Y : ℂ → ℂ)
    (mem : ∀ z ∉ L, (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : z ∉ L), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z/2,1])
    (a₄ a₆ : K)
    (curve : ∀ z ∉ L, (Y z/2)^2 = X z^3 + algebraMap K ℂ a₄ * X z + algebraMap K ℂ a₆) :
    ∀ (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1),
      let s := -pivotRatios e 1 y hy 0
      let w := -pivotRatios e 1 y hy 2
      w * (1 - algebraMap K ℂ a₄ * s * w - algebraMap K ℂ a₆ * w ^ 2) = s ^ 3 := by
  intro y hy
  obtain ⟨z,rfl⟩ := onto y
  by_cases hz : z ∈ L
  · have he : u z = u 0 := (ker z hz).trans (map_zero u).symm
    revert hy
    rw [he]
    intro hy
    rw [p₀]
    simp
  have hn := (affineCoord_ne ((u z).toMul.left ≫ e) 2 (mem z hz) 1).mpr hy
  have hc : affineCoord ((u z).toMul.left ≫ e) 2 (mem z hz) 1 = Y z / 2 := (chartEval e 2 (u z).toMul (mem z hz) 1).symm.trans (congrFun (coords z hz) 1)
  rw [hc] at hn
  have ny : Y z ≠ 0 := by
    change Y z / 2 ≠ 0 at hn
    exact fun h => hn (by rw [h,zero_div])
  obtain ⟨_,hp⟩ := vectorProjectiveInfinity e (u z) (X z) (Y z) (mem z hz) (coords z hz) ny
  rw [hp]
  exact vectorPlaneCalc _ _ _ _ ny (curve z hz)

#print axioms vectorPlaneEvaluate
end Q484.HeightFull
