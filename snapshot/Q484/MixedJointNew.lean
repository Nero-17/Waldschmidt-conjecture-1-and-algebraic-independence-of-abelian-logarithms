import Q484.Spectral.SJActualInjective23
import Q484.Rank.JointExplicitAll
import Q484.ReceivingFull.AllPlacesMixedLogarithm
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain
open Q484.QuantTheta
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Rank
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open scoped TensorProduct
open Q484.Perimeter Q484.Spectral

set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
open Matrix
attribute [local instance] schemePointZariski
open Q484.Crystal.NeroFirstCopy Q484.Tensor
theorem jointFinalFromSpectrum (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
    (source : n7PositiveExtension)
    (boundary : sjATG71N7 n6CompleteTargets)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (height : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SymmetricHeight A)
    (dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      [Algebra.IsAlgebraic ℚ Ω] (A : AbelianVariety Ω), Q484.Rank.BostDimension A)
    (torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L], powerTorsionSource K L)
    (cor : corpetModel)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (fw : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
      (E : VectorExtension A) {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E emb i q)

    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} (G : VectorExtension A) (R : G.points)
    {n : ℕ} (D : G.parameters (Fin n)) (hg : G.goodParameters D) :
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
    ∃ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f ∧
    (∀ g, NormalizedLog p (algebraMap K L) g → g = f) ∧
    ∀ {t : ℕ} (u : Kˣ), (u : K) = p → ∀ α : Fin t → Kˣ,
    (let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let w := fun i => (f (α i)).toAdd
    RingHom.ker (aeval (Sum.elim (log R) w) : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
        {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
          affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
            {v | (∏ i, α i ^ v i) ∈ muInfinityPowers u})) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim (log R) w))) =
      ↑(M.rank + explicitToricRank u α)) ∧
    ∀ (g : Kˣ →* Multiplicative L) (b : K), (g u).toAdd = algebraMap K L b →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : Kˣ, ‖algebraMap K L (x : K) - 1‖ < ε → g x = f x) →
    ∃ v : Fin t → ℚ, (∀ i, IsPrimeValue p (algebraMap K L (α i : K)) (v i)) ∧
    let δ := Sum.elim (0 : Fin n → K) (fun i => (v i : K) * b)
    let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let y := Sum.elim (log R) (fun i => (g (α i)).toAdd)
    RingHom.ker (aeval y : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.comap (branchShift δ).toAlgHom
        (Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
          {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
            affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
              {v | (∏ i, α i ^ v i) ∈ muInfinityPowers u}))) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
      ↑(M.rank + explicitToricRank u α) := by
  obtain ⟨flux, seed⟩ := firstSpectrumActualInjective23 source boundary plane
  exact arbitrary_joint_explicit_all
    (all_places_mixed_logarithm refs cd lgk flux seed height dimension torsion cor ball fw)
    (fun B => (dimension B).classification) p hd G R D hg

#print axioms jointFinalFromSpectrum
end Q484.Rank

