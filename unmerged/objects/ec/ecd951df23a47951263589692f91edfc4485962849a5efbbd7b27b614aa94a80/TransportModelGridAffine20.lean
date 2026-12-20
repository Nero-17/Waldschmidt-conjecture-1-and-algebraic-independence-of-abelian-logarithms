import Q484.Crystal.TraceTransportPrimitiveU
import Q484.CrystalFull.TransportModelOpposite20
import Q484.CrystalFull.TransportModelFull20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential Polynomial
universe u
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency true
theorem pdModelGridAffine20 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {U : Type u} [CommRing U] [Algebra R U] {K : Ideal U} (d : DividedPowers K)
    (hK : K = I.map (algebraMap R U)) (hg : g.IsDPMorphism d (algebraMap R U))
    {L : Type u} (l : L → W.CoordinateRing →ₐ[R] U)
    (diff : ∀ i j x, l i x - l j x ∈ K) :
    ∃ E : PrimitiveSystem R (W.CoordinateRing) U L,
      E.f = l ∧ (∀ i, E.pull i = freeFormPull (l i)) ∧
      ∀ hs : (N : U) = 0, Nonempty (TraceChartSystem E K d pos hs) := by
  have hs : (N : U) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R U) hN
  obtain ⟨mo,central,⟨tower⟩⟩ := pdModelOpposite20 (R:=R) (D:=U) (M:=Ω[U⁄R])
  letI := mo
  letI := central
  letI := tower
  let x := fun i => l i (AdjoinRoot.of W.polynomial X)
  let y := fun i => l i (AdjoinRoot.root W.polynomial)
  have base (i : L) : (W.map (algebraMap R U)).Equation (x i) (y i) :=
    trace_transport_u_equation W (l i)
  choose a b bez using fun i => smooth_partials_coprime (W.map (algebraMap R U)) (base i)
  obtain ⟨P,E,ef,ei,px,py,_,_,pull⟩ :=
    trace_transport_primitive_u W g d hK hg pos hs x y a b
      (fun i j => diff i j _) (fun i j => diff i j _) base bez
  have hp : P.f = l := funext fun i => trace_transport_u_ext W _ _ (px i) (py i)
  refine ⟨E,ef.trans hp,?_,fun _ => ⟨⟨P,ef,ei,pull⟩⟩⟩
  intro i
  apply LinearMap.ext
  refine kahler_add_ext _ _ ?_
  intro z w
  rw [pull,hp,freeFormPull_pair]

#print axioms pdModelGridAffine20
end Q484.CrystalFull
