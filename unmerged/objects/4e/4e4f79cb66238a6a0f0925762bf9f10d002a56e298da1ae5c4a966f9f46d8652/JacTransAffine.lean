import Q484.Unnumbered.JacTrans
import Q484.Curve.TranscendentalSupport
import Q484.Curve.AnalyticStack
import Q484.Curve.StackedGraph

namespace Q484.Curve
open Filter Topology PowerSeries

theorem jac_trans_affine {F K L T : Type} {ι E : Type*}
    [Field F] [Field K] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [CommRing T] [IsDomain T] [Algebra F T] [Algebra T K] [IsFractionRing T K]
    [Algebra F K] [IsScalarTower F T K] [Algebra F L] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]
    (V : Submodule L E) (f : L → E) (hzero : f 0 ∈ V)
    (n b m g rank : ℕ) (hg : g = Fintype.card ι * n * (b * n))
    (hr : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g)
    (v : L → T →ₐ[F] L) (s : T) (hs : Transcendental F (v 0 s))
    (hk : Algebra.trdeg F K ≤ 1)
    (e : (Fin (m*n) ⊕ Fin (b*n-m*n)) ≃ Fin (b*n))
    (M : ι → Matrix (Fin (m*n)) (Fin (b*n)) L)
    (generic : AlgebraicIndependent F (fun i : Σ _ : ι, Fin (m*n) × Fin (b*n) =>
      M i.1 i.2.1 i.2.2))
    (R : ι → E →ₗ[L] (Fin (b*n) → L))
    (rows : ∀ y ∈ V, ∀ j, R j y ∈ Submodule.span L (Set.range fun k => M j k))
    (A : ι → (Fin (b*n) → F) →ₗ[F] K) (hinj : ∀ j, Function.Injective (A j))
    (ω : L → L) (ht : ω 0 ≠ 0)
    (he : ∀ j p, (fun z => R j (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * affineGermEval v z (A j (Pi.single p 1))) :
    annihilatorIdeal V (localIntegralTaylor f) = RingHom.ker (constantCoeff (R := L)) := by
  obtain ⟨u,hu⟩ := affine_transcendental_embedding K (v 0) hk s hs
  letI : Algebra K L := u.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun a => (u.commutes a).symm
  obtain ⟨x,hx,hgraph⟩ := stackedGraph (fun _ : ι => b*n) (fun _ => m*n) (fun _ => e) M generic
  refine jac_trans_reduced V (localIntegralTaylor f) (by rwa [localIntegralTaylor_zero])
    n b m g rank hg hr hgap x hx hk e R (fun y hy j => hgraph j _ (rows y hy j))
    A hinj (ω 0) ht ?_
  intro j p
  have h0 : differentialCoeffs (localIntegralTaylor f) 0 = deriv f 0 := by
    simp [differentialCoeffs,localIntegralTaylor,iteratedDeriv_succ]
  rw [h0,← affineGermEval_zero (K := K) v hu]
  exact (he j p).eq_of_nhds

#print axioms jac_trans_affine
end Q484.Curve


