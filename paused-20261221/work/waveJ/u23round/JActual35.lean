import Q484.Main.AffineRanks
namespace Q484.Main
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open Q484.OneEquation Q484.Rank Q484.Spectral Q484.Tensor
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ} {A B : AbelianVariety K}

theorem affine_from_kernel (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (E : VectorExtension B) (G : VectorExtension A) (hE : E.universal)
    (f : B.variety ⟶ A.variety) [IsMonHom f] [IsClosedImmersion f.left]
    (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    (D : G.parameters (Fin n)) (hg : G.goodParameters D)
    (log : G.points →+ (Fin n → L)) (hl : G.normalizedLog p D log)
    (R : G.points) (hr : (B.trivialExtension.pointMap A.trivialExtension f).range =
      componentIn (pointClosure (AddSubgroup.zmultiples (G.project (fieldSource K) R))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)) 
    (j : E.total ⟶ G.total) [IsMonHom j] (hcomm : j ≫ G.projection = E.projection ≫ f)
    (a : ℕ) (ha : 0 < a) (Q : E.points)
    (hz : G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0) :
    ∃ c : Fin n → K,
      G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 ∧
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
      let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
      RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank := by
  have hf : B.trivialExtension.pointMap A.trivialExtension f (E.project (fieldSource K) Q) =
      a • G.project (fieldSource K) R := by
    rw [map_sub, map_nsmul, sub_eq_zero] at hz
    rw [hz]
    change Additive.ofMul ((Q.toMul ≫ E.projection) ≫ f) =
      Additive.ofMul ((Q.toMul ≫ j) ≫ G.projection)
    rw [Category.assoc, Category.assoc, hcomm]
  exact affine_relations refs flux seed p hd E G hE f C hc D hg log hl R hr j hcomm a ha Q hf
end
end
end Q484.Main
