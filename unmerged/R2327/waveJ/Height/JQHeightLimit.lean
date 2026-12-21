import JPHeightLimit
import JLHeightChart
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter
open scoped CategoryTheory.MonObj Topology
namespace Q484.AddChange
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}

-- Q484 lines 912 and 1856. Every multiple may use its own field and chart.
def arbitrarySegreValue (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (r : ℝ) : Prop :=
  ∃ (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
    (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F),
    (∀ i j, σ (x (i,j) / x (a,b)) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j) ∧
    r = Height.logHeight x / Module.finrank ℚ F

theorem segre_limit_any_chart (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (q : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (bound : silvermanWitnessBound (A := A) e h C)
    (z : A.pointsOver (AlgebraicClosure K)) (H : ℕ → ℝ)
    (rep : ∀ m : ℕ, arbitrarySegreValue (A := A) e (m • z) (H m)) :
    (∀ m : ℕ, |H m - (m : ℝ)^2 * (h z + h (-z))| ≤ 2*C) ∧
    ∀ r : ℝ, Tendsto (fun m : ℕ => H m / (m : ℝ)^2) atTop (𝓝 r) ↔
      r = h z + h (-z) := by
  obtain ⟨G,witness,err,lim⟩ := silverman_segre_limit (A := A) e h C q bound z
  have eq : H = G := by
    funext m
    obtain ⟨a,b,ha,hb,F,fF,nF,kF,σ,x,hx,ex⟩ := rep m
    obtain ⟨c,d,hc,hd,T,nf,y,one,coords,ey⟩ := witness m
    rw [ex, ey]
    refine segreChartHeight_independent e (m • z) a b c d ha hb hc hd σ T.val x y hx ?_
    intro i j
    rw [one, div_one, coords]
  rw [eq]
  exact ⟨err,lim⟩

#print axioms segre_limit_any_chart
end Q484.AddChange
