import JKGeoSequence
import JVGeoCorpet

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem corpet_of_saturated_model
    (model : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I) (P : ℕ → A.pointsOver L),
      (∀ n, ∃ m : ℕ, 0 < m ∧ m • P n = 0) →
      ∀ (hj : ∀ n, inChart ((P n).toMul.left ≫ f) j),
      (∀ n k, ‖affineCoord ((P n).toMul.left ≫ f) j (hj n) k‖ ≤ 1) →
      ∃ (R : CommRingCat.{0}) (φ : ℕ → R →+* valuationSubring p L)
        (π g : R) (ρ : ℝ), 0 < ρ ∧
        (∀ᶠ n in atTop, ‖(φ n π : L)‖ = ρ) ∧
        (∀ n, (φ n g : L) = affineCoord ((P n).toMul.left ≫ f) j (hj n) i) ∧
        ((∀ x ∈ JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => g))),
          Tendsto (fun n => reductionDistance p L (φ n x : L) (φ n x).property)
            atTop (𝓝 0)) → ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i)) :
    corpetReduction := by
  apply corpetReduction_of_torsion_sequences
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  intro P tors hj integral lim
  obtain ⟨R,φ,π,g,ρ,hρ,hπ,hg,hcor⟩ :=
    model p L dense K M A I f hproj i j P tors hj integral
  apply hcor
  intro x hx
  refine reductionDistance_tendsto_of_eval_saturation p L φ (fun _ : Unit => g)
    ?_ π x hx ρ hρ hπ
  intro a
  simp only [reductionDistance_eq, hg]
  exact lim

end Q484.Main
