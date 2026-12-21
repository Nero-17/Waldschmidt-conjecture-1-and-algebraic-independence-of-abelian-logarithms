import JActualEighth16
import Q484.QuantFull.AllPlacesBoundedDegree
open Module
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain
open Q484.QuantTheta
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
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
open Q484.Quant
theorem native16QuotientIntegerSubsets (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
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

    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) :
    let g := finrank K (lieSpace A.variety A.origin)
    ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
    ∀ x : A.points, A.cyclicDense x →
    ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
    ∀ a : T → Kˣ, independentModP u a →
    ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
    0 < g + Fintype.card T →
    ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) (d*r) < D →
    let z := Sum.elim (A.basisLog b p L x) (fun i => (f (a i)).toAdd)
    ∃ c : ℝ, 0 < c ∧ ∀ (J : Type) (e : J ↪ (Fin g ⊕ T)),
      ∀ q : MvPolynomial J ℤ, q ≠ 0 → q.totalDegree ≤ d*r →
      ∀ H : ℝ, 2 ≤ H → (∀ m, |(q.coeff m : ℝ)| ≤ H) →
      0 < ‖eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ L) q)‖ ∧
      -Real.log ‖eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ L) q)‖ ≤
        (2 : ℝ) ^ (c * Real.log H ^ D) := by
  intro g b x hx T _ u hp a ha f hf hpos d r hdeg hr D hD z
  letI : IsUltrametricDist L := (local_norm p L).1
  have hfull : ExactHeightMeasure z (d*r) D :=
    (eighth16QuotientMixed refs cd lgk flux seed height dimension torsion cor ball fw
      K p L hd A E hu b x hx T u hp a ha f hf hpos d r hdeg hr D hD).1
  have hpositive : 0 < D := lt_of_le_of_lt (by unfold criticalExponent; positivity) hD
  obtain ⟨c,hc,bound⟩ := (exactHeightMeasure_iff_integral hpositive.le).mp hfull
  refine ⟨c,hc,?_⟩
  intro J e q hq hdegree H hH hh
  have hne : rename e q ≠ 0 := by
    intro he
    exact hq (rename_injective (R := ℤ) e e.injective (he.trans (map_zero _).symm))
  have hcoeff (m : (Fin g ⊕ T) →₀ ℕ) : |((rename e q).coeff m : ℝ)| ≤ H := by
    by_cases hm : (rename e q).coeff m = 0
    · rw [hm, Int.cast_zero, abs_zero]
      exact le_trans (by norm_num) hH
    obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e q m hm
    rw [coeff_rename_mapDomain e e.injective]
    exact hh a
  have heval : eval z (MvPolynomial.map (algebraMap ℤ L) (rename e q)) =
      eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ L) q) := by
    rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map, ← aeval_def, ← aeval_def, aeval_rename]
  have hb := bound _ hne ((totalDegree_rename_le _ _).trans hdegree) H hH hcoeff
  rw [heval] at hb
  exact hb

#print axioms native16QuotientIntegerSubsets
end Q484.ReceivingFull
