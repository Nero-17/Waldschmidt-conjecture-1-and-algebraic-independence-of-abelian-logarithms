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


open Q484.Mixed Q484.General

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open scoped TensorProduct
open Q484.Perimeter Q484.Spectral

set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
theorem all_places_mixed_logarithm (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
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
    allPlacesMixedLogarithm := by
  by_contra failure
  have h := mixed_presented_failure refs cd lgk flux seed height dimension torsion cor failure
  unfold PresentedFailure at h
  refine h.elim ?_
  intro Ω h
  refine h.elim ?_
  intro fΩ h
  refine h.elim ?_
  intro cΩ h
  refine h.elim ?_
  intro acΩ h
  refine h.elim ?_
  intro algΩ h
  refine h.elim ?_
  intro p h
  refine h.elim ?_
  intro hp h
  refine h.elim ?_
  intro L h
  refine h.elim ?_
  intro fL h
  refine h.elim ?_
  intro cL h
  refine h.elim ?_
  intro nL h
  refine h.elim ?_
  intro cpL h
  refine h.elim ?_
  intro acL h
  refine h.elim ?_
  intro aL h
  refine h.elim ?_
  intro K h
  refine h.elim ?_
  intro fK h
  refine h.elim ?_
  intro nK h
  refine h.elim ?_
  intro aK h
  refine h.elim ?_
  intro acK h
  refine h.elim ?_
  intro bK h
  refine h.elim ?_
  intro tK h
  refine h.elim ?_
  intro σ h
  refine h.elim ?_
  intro τ h
  refine h.elim ?_
  intro tC h
  refine h.elim ?_
  intro A h
  letI : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  refine h.elim ?_
  intro E h
  refine h.elim ?_
  intro n h
  refine h.elim ?_
  intro T h
  refine h.elim ?_
  intro tF h
  refine h.elim ?_
  intro ne h
  refine h.elim ?_
  intro c h
  refine h.elim ?_
  intro l h
  refine h.elim ?_
  intro R h
  refine h.elim ?_
  intro u h
  refine h.elim ?_
  intro a h
  refine h.elim ?_
  intro g h
  obtain ⟨hn,dense,hi,hu,hgu,hc,hgc,hl,hd,hp',ha,hg,periods,hrows⟩ := h
  obtain ⟨ex,basis,comparison,t,onto,hexp,inc,ht,hev,e,he,h0,add,hder,han,rows⟩ := hrows
  exact no_presented_witness (Ω := Ω) (p := p) E R c l hl e u a g hg ex basis t hc
    ball hexp onto ht (fw E) refs (torsion K) (height A) (dimension _) hgu hgc periods hn h0 rows

#print axioms all_places_mixed_logarithm
end Q484.ReceivingFull
