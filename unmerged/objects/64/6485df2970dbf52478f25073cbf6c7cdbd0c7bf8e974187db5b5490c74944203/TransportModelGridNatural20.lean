import Q484.CrystalFull.TransportModelFull20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
theorem pdModelGridNatural20 {R U V : Type u} [CommRing R] [CommRing U] [CommRing V]
    [Algebra R U] [Algebra R V] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {K : Ideal U} {M : Ideal V} {d : DividedPowers K} {h : DividedPowers M}
    (hg : g.IsDPMorphism d (algebraMap R U))
    (p : U →ₐ[R] V) (hp : d.IsDPMorphism h p.toRingHom)
    {L L' : Type u} {hs : (N : U) = 0} {ht : (N : V) = 0}
    {E : PrimitiveSystem R (pdAffineIntersection W) U L}
    {F : PrimitiveSystem R (pdAffineIntersection W) V L'}
    (P : TraceChartSystem E K d pos hs) (Q : TraceChartSystem F M h pos ht)
    (i j : L) (k m : L') (hi : p.comp (E.f i) = F.f k) (hj : p.comp (E.f j) = F.f m)
    (ω : Ω[pdAffineIntersection W⁄R]) :
    p (E.integral i j ω) = F.integral k m ω := by
  obtain ⟨D',hD,hA,J,e,a,b,_,ab,env⟩ := pdDiagonalEnvelope20 g (pdAffineIntersection W)
  letI := hD
  letI := hA
  have hn : (N : D') = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R D') hN
  have diff (x : pdAffineIntersection W) : E.f i x - E.f j x ∈ K := by
    rw [P.ef,← P.atlas.target j i,← P.atlas.target j j]
    exact trace_path_eval_diff _ _ (P.atlas.zero j) (P.atlas.mem j i) _
  obtain ⟨f,⟨hf,fl,fr⟩,_⟩ := env U K d hg (E.f i) (E.f j) diff
  obtain ⟨t,read⟩ := pdUniversalEdge20 W (pdAffineIntersection W) e a b ab pos hn 0 ω
  have x := read U K d hs f hf L P.atlas i j (fl.trans (by rw [P.ef])) (fr.trans (by rw [P.ef]))
  have left : (p.comp f).comp a = Q.atlas.f k := by
    rw [AlgHom.comp_assoc,fl,hi,Q.ef]
  have right : (p.comp f).comp b = Q.atlas.f m := by
    rw [AlgHom.comp_assoc,fr,hj,Q.ef]
  have y := read V M h ht (p.comp f) (DividedPowers.IsDPMorphism.comp h hp hf)
    L' Q.atlas k m left right
  rw [AlgHom.comp_apply,x,map_zero,map_zero,zero_sub,zero_sub,map_neg,neg_inj] at y
  rw [P.ei,Q.ei]
  exact y
#print axioms pdModelGridNatural20
end Q484.CrystalFull

