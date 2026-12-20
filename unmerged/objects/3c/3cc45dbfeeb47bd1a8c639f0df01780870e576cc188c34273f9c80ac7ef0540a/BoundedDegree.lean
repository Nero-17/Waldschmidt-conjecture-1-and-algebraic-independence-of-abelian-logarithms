import Q484.QuantFull.NoMeasureWitnessAll
import Q484.QuantFull.MixedMeasurePresentedAll
import Q484.QuantFull.BoundedOfLocal
import Q484.OneEquation.NoPresentedWitness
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


open Q484.Mixed Q484.General Q484.Quant

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open scoped TensorProduct
open Q484.Perimeter Q484.Spectral

set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
theorem bounded_degree_mixed_logarithm (refs : MixedArithmeticReferences) (cd : productKummerLower) (main : allPlacesMixedLogarithm)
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
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E emb i q) :
    boundedDegreeMixedLogarithm := by
  apply boundedOfLocal main
  intro Ω fΩ cΩ acΩ algΩ L fL cL p hp nL cpL acL aL dense B U hu n C hc log hl x hd T tF w hw b hb f hf hn r D hr hex
  by_contra failure
  have hD : 0 < D := lt_of_le_of_lt (by unfold criticalExponent; positivity) hex
  letI : Nonempty (Fin n ⊕ T) := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_sum, Fintype.card_fin] using hn)
  obtain ⟨K,fK,nK,aK,acK,bK,tK,σ,τ,tC,A,E,c,l,R,u,a,g,⟨imag,himag⟩,hU,hU',good,hC',hlog,hdy,hp',ha,hg,
    periods,ex,basis,comparison,co,onto,hexp,inc,ht,hev,e,he,h0,add,hder,han,eqn,ind,bad,witness⟩ :=
    mixedMeasurePresentedAll refs main cd (fun A => (height A).projective)
      dimension torsion cor dense hu hc hl hd hw hb hf hn hD failure
  letI : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  have hcrit : criticalExponent (Fintype.card (Fin n ⊕ T)) r < D := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hex
  exact no_measure_witness_all (Ω:=Ω) (p:=p) E R c l hlog e u a g hg ex basis co comparison inc good
    ball hexp onto ht (fw E) refs (torsion K) (height A) (dimension _) hU' hC' periods h0
    imag himag flux seed hr hcrit witness

#print axioms bounded_degree_mixed_logarithm
end Q484.ReceivingFull
