import Q484.CrystalFull.TransportModelFull20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency true
theorem pdModelGridPrimitive20 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {U : Type u} [CommRing U] [Algebra R U] {K : Ideal U} (d : DividedPowers K)
    (hK : K = I.map (algebraMap R U)) (hg : g.IsDPMorphism d (algebraMap R U))
    {L : Type u} (l : L → pdAffineIntersection W →ₐ[R] U)
    (diff : ∀ i j x, l i x - l j x ∈ K) :
    ∃ E : PrimitiveSystem R (pdAffineIntersection W) U L,
      E.f = l ∧ (∀ i, E.pull i = freeFormPull (l i)) ∧
      ∀ hs : (N : U) = 0, Nonempty (TraceChartSystem E K d pos hs) := by
  have hs : (N : U) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R U) hN
  obtain ⟨P,hP⟩ := trace_path_local_atlas W (pdAffineIntersection W) d pos hs l diff
  obtain ⟨D',hD,hA,J,e,a,b,_,ab,env⟩ := pdDiagonalEnvelope20 g (pdAffineIntersection W)
  letI := hD
  letI := hA
  have hn : (N : D') = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R D') hN
  have deriv (i j : L) (ω : Ω[pdAffineIntersection W⁄R]) :
      D R U (P.integral d pos hs i j ω) = freeFormPull (l j) ω - freeFormPull (l i) ω := by
    obtain ⟨f,⟨hf,fl,fr⟩,_⟩ := env U K d hg (l i) (l j) (diff i j)
    obtain ⟨t,ht⟩ := pdUniversalEdge20 W (pdAffineIntersection W) e a b ab pos hn 0 ω
    have hc := pdEdgeClosed20 W e a b ab pos hn 0 ω ω (by rw [sub_self,map_zero,sub_zero]) t ht
    have h := freeFormPull_baseRel g d e hK hg f hf _ hc
    have ft := ht U K d hs f hf L P i j (fl.trans (by rw [hP])) (fr.trans (by rw [hP]))
    rw [map_zero,zero_sub] at ft
    rw [map_sub,map_add,freeFormPull_D,freeFormPull_comp,freeFormPull_comp,fl,fr,ft,map_neg] at h
    have eq := sub_eq_zero.mp h
    rw [← eq]
    abel
  refine ⟨{ f := l
            pull := fun i => freeFormPull (l i)
            integral := P.integral d pos hs
            pull_D := fun i => freeFormPull_D (l i)
            dI := deriv
            Id := ?_
            triangle := fun i j k w => DFunLike.congr_fun (P.integral_triangle d pos hs i j k) w },
    rfl,fun _ => rfl,?_⟩
  · intro i j x
    rw [P.integral_exact,hP]
  · intro hs'
    refine ⟨⟨P,hP.symm,rfl,?_⟩⟩
    intro i x y
    change freeFormPull (l i) (x • D R (pdAffineIntersection W) y) = P.f i x • D R U (P.f i y)
    rw [hP]
    exact freeFormPull_pair (l i) x y
#print axioms pdModelGridPrimitive20
end Q484.CrystalFull

