import JActualSecond14
import Q484.MixedFull.JointFinalAll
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
theorem third14EmptyJoint (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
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

    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} (G : VectorExtension A) (R : G.points)
    (D : G.parameters (Fin 0)) (hg : G.goodParameters D) :
    ∃ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f ∧
    (∀ g, NormalizedLog p (algebraMap K L) g → g = f) ∧
    ∀ {t : ℕ} (u : Kˣ), (u : K) = p → ∀ α : Fin t → Kˣ,
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (fun i => (f (α i)).toAdd))) =
        ↑(explicitToricRank u α) := by
  obtain ⟨log,hn,B,i,mon,closed,component,E,hu,d,C,hc,j,monj,hj,a,Q,c,ha,dense,hproj,hlog,f,hf,huniq,all⟩ :=
    jointFinalAll refs cd lgk flux seed height dimension torsion cor ball fw p hd G R D hg
  letI := monj
  refine ⟨f,hf,huniq,?_⟩
  intro t u hp α
  exact Q484.Native1421.emptyAbelianToricTrdeg
    (E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j)))
    (log R) (fun i => (f (α i)).toAdd) (explicitToricRank u α) (all u hp α).1.2
end Q484.Rank
