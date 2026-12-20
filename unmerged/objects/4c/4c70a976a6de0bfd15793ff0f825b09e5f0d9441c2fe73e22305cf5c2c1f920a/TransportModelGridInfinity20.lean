import Q484.Crystal.TraceTransportInfinityGraph
import Q484.Crystal.TraceTransportInfinitySmooth
import Q484.CrystalFull.TransportModelOpposite20
import Q484.CrystalFull.TransportModelFull20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential Polynomial WeierstrassCurve
universe u
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency true
theorem pdModelGridInfinity20 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {U : Type u} [CommRing U] [Algebra R U] {K : Ideal U} (d : DividedPowers K)
    (hK : K = I.map (algebraMap R U)) (hg : g.IsDPMorphism d (algebraMap R U))
    {L : Type u} (l : L → pdInfinityRing W →ₐ[R] U)
    (diff : ∀ i j x, l i x - l j x ∈ K) :
    ∃ E : PrimitiveSystem R (pdInfinityRing W) U L,
      E.f = l ∧ (∀ i, E.pull i = freeFormPull (l i)) ∧
      ∀ hs : (N : U) = 0, Nonempty (TraceChartSystem E K d pos hs) := by
  have hs : (N : U) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R U) hN
  obtain ⟨mo,central,⟨tower⟩⟩ := pdModelOpposite20 (R:=R) (D:=U) (M:=KaehlerDifferential R U)
  letI := mo
  letI := central
  letI := tower
  let x := fun i => l i (AdjoinRoot.of (pdInfinityPolynomial W) X)
  let z := fun i => l i (AdjoinRoot.root (pdInfinityPolynomial W))
  have base (i : L) : pdInfinityEq W (x i) (z i) = 0 := trace_infinity_image W (l i)
  have cop (i : L) : IsCoprime (pdInfinityFx W (x i) (z i)) (pdInfinityFz W (x i) (z i)) := by
    have hi : pdInfinityEq (W.map (algebraMap R U)) (x i) (z i) = 0 := by
      simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
        Algebra.algebraMap_self_apply] using base i
    simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using trace_transport_inf_smooth (W.map (algebraMap R U)) _ _ hi
  choose a b bez using cop
  obtain ⟨P,E,coords,_,_,_,ef,ei,pull⟩ :=
    trace_infinity_atlas_graph W d pos hs g hK hg x z a b
      (fun i j => diff i j _) (fun i j => diff i j _) base bez
  have hp : P.f = l := funext fun i => trace_infinity_ext W _ _ (coords i).1 (coords i).2
  refine ⟨E,ef.trans hp,?_,fun _ => ⟨⟨P,ef,ei,pull⟩⟩⟩
  intro i
  apply LinearMap.ext
  refine kahler_add_ext _ _ ?_
  intro z w
  rw [pull,hp,freeFormPull_pair]

#print axioms pdModelGridInfinity20
end Q484.CrystalFull


