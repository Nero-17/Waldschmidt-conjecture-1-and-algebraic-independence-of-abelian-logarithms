import Q484.Main.TupleRanks
import Q484.Rank.ExtensionAnyLift
import Q484.Rank.UniversalTuple

namespace Q484.Main
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open Q484.OneEquation Q484.Rank Q484.Spectral Q484.Tensor
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski

theorem universal_from_references (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    allPlacesUniversalLogarithm := by
  obtain ⟨cost,h⟩ := seed
  exact (logarithms_all_places refs.inputs ordinaryTargets (fun _ ht => ht.1)
    (fun _ ht => ht.2) flux (probeEuclideanTarget cost) h id (fun _ _ => rfl)).1

section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ} {A B : AbelianVariety K}

theorem affine_relations (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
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
    (hf : B.trivialExtension.pointMap A.trivialExtension f (E.project (fieldSource K) Q) =
      a • G.project (fieldSource K) R) :
    ∃ c : Fin n → K,
      G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 ∧
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
      let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
      RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank := by
  exact extension_any_lift (universal_from_references refs flux seed)
    p hd E G hE f C hc D hg log hl R hr j hcomm a ha Q hf
end

set_option maxHeartbeats 1800000 in
theorem universal_ranks (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (polar : ∀ (A B : AbelianVariety K) (i : B.variety ⟶ A.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : A.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    {I : Type} [Fintype I] {H : AbelianVariety K}
    (F : VectorExtension H) (hF : F.universal) (x : I → F.points) :
    ∃ (A : AbelianVariety K) (π : I → (A.variety ⟶ H.variety)),
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : I => H.variety) A.variety π)) ∧
    ∃ (G : VectorExtension A), G.universal ∧
    ∃ q : I → (G.total ⟶ F.total), (∀ i, IsMonHom (q i)) ∧
      (∀ i, q i ≫ F.projection = G.projection ≫ π i) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : I => F.total) G.total q)) ∧
    ∃ R : G.points, (∀ i, R.toMul ≫ q i = (x i).toMul) ∧
    ∃ (n : ℕ) (D : G.parameters (Fin n)), G.goodParameters D ∧
    ∃ (log : G.points →+ (Fin n → L)), G.normalizedLog p D log ∧
    ∃ (B : AbelianVariety K) (i : B.variety ⟶ A.variety) (_ : IsMonHom i),
    IsClosedImmersion i.left ∧ (B.trivialExtension.pointMap A.trivialExtension i).range =
      componentIn (pointClosure (AddSubgroup.zmultiples (G.project (fieldSource K) R))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety) ∧
    ∃ (E : VectorExtension B), E.universal ∧
    ∃ (d : ℕ) (C : E.parameters (Fin d)) (hc : E.goodParameters C)
      (j : E.total ⟶ G.total) (_ : IsMonHom j), j ≫ G.projection = E.projection ≫ i ∧
    ∃ (a : ℕ) (Q : E.points) (c : Fin n → K), 0 < a ∧ B.cyclicDense (E.project (fieldSource K) Q) ∧
      G.project (fieldSource K) (a • R - E.pointMap G j Q) = 0 ∧
      log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c ∧
      let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
      RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank ∧
      M.rank = 2 * Module.finrank K (lieSpace B.variety B.origin) := by
  exact universal_tuple (universal_from_references refs flux seed) (fun B => refs.dimension B)
    p hd polar F hF x

#print axioms affine_relations
#print axioms universal_ranks
end
end Q484.Main
