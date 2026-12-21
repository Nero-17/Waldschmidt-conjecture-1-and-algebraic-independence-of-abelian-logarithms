import JPHeightAbsolute
import JMHeightQuadratic

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (q : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (bound : silvermanWitnessBound (A := A) e h C)

include q bound

/-- The witness of silverman_segre_bound is normalized at its own pivot.
segreAbsolute_comparison transports its error unchanged to every chart. -/
theorem silverman_segre_all_representatives
    (z : A.pointsOver (AlgebraicClosure K)) (c d : Fin n)
    (hc : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    {F : Type} [Field F] [NumberField F] [Algebra K F]
    (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F)
    (hx : ∀ i j, σ (x (i,j) / x (c,d)) =
      pivotRatios e c z hc i * pivotRatios e d (-z) hd j) :
    |Height.logHeight x / Module.finrank ℚ F - (h z + h (-z))| ≤ 2 * C := by
  obtain ⟨a,b,ha,hb,T,nf,w,hw,rep,estimate⟩ :=
    (silverman_segre_bound e h C q bound).2.2 z
  letI : NumberField T := nf
  have ratios (i j : Fin n) : T.val (w (i,j) / w (a,b)) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j := by
    rw [hw, div_one, rep]
  exact segreAbsolute_comparison e z a b ha hb T.val w ratios
    (fun t => h t + h (-t)) (2 * C) estimate c d hc hd σ x hx

/-- The same constant works for every multiple, including zero. -/
theorem silverman_segre_nsmul_representative
    (m : ℕ) (z : A.pointsOver (AlgebraicClosure K)) (c d : Fin n)
    (hc : (m • z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-(m • z)).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    {F : Type} [Field F] [NumberField F] [Algebra K F]
    (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F)
    (hx : ∀ i j, σ (x (i,j) / x (c,d)) =
      pivotRatios e c (m • z) hc i * pivotRatios e d (-(m • z)) hd j) :
    |Height.logHeight x / Module.finrank ℚ F - (m : ℝ)^2 * (h z + h (-z))| ≤ 2 * C := by
  rw [← (silverman_segre_bound e h C q bound).1 m z]
  exact silverman_segre_all_representatives e h C q bound (m • z) c d hc hd σ x hx

#print axioms silverman_segre_nsmul_representative
end Q484.AddChange
