import Q484.CrystalFull.TransportModelClosed20
import Q484.CrystalFull.TransportModelEdge20
import Q484.CrystalFull.TransportModelEnvelope20
import Q484.CrystalFull.TransportFreeAugmented19
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
theorem pdModelFull20 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D)
      (J : Ideal D) (e : DividedPowers J) (a b : pdAffineIntersection W →ₐ[R] D),
      g.IsDPMorphism e (algebraMap R D) ∧ (∀ z, a z - b z ∈ J) ∧
      (∀ (S : Type u) [CommRing S] [Algebra R S] (M : Ideal S) (h : DividedPowers M),
        g.IsDPMorphism h (algebraMap R S) → ∀ l q : pdAffineIntersection W →ₐ[R] S,
        (∀ x, l x - q x ∈ M) →
          ∃! f : D →ₐ[R] S, e.IsDPMorphism h f.toRingHom ∧ f.comp a = l ∧ f.comp b = q) ∧
      ∀ v : R × R, ∃ t : D,
      (let z := ((traceTransportBasis W).vector v).val
       pdEdgeRead20 e a b pos z.2
         (KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2) t) ∧
      (let z := ((traceTransportBasis W).vector v).val
       let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
       let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
       KaehlerDifferential.D R D t + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R e) ∧
      ∀ (A : WeierstrassCurve.Affine R) (q : ℕ) (P : TraceFrobAction g N A W q),
      let z := ((traceTransportBasis W).vector v).val
      let i := P.cover.l P.start

      ∀ (K : Ideal (pdAffineIntersection A)) (d : DividedPowers K)
        (hs : (N : pdAffineIntersection A) = 0) (H : TraceChartSystem P.cover.both K d pos hs),
        g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)) →
        ∀ l, ∃! y : D →ₐ[R] pdAffineIntersection A,
          e.IsDPMorphism d y.toRingHom ∧ y.comp a = P.cover.both.f i ∧
          y.comp b = P.cover.both.f l ∧ y t = P.cover.both.f i z.2 -
            P.cover.both.integral i l
              (KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2) := by
  obtain ⟨D,hD,hA,J,e,a,b,base,ab,env⟩ := pdDiagonalEnvelope20 g (pdAffineIntersection W)
  letI := hD
  letI := hA
  have hn : (N : D) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R D) hN
  refine ⟨D,hD,hA,J,e,a,b,base,ab,env,?_⟩
  intro v
  let w := ((traceTransportBasis W).vector v).val
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) w.1.2
  obtain ⟨t,ht⟩ := pdUniversalEdge20 W (pdAffineIntersection W) e a b ab pos hn w.2 ω
  refine ⟨t,ht,?_,?_⟩
  · let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) w.1.1
    exact pdEdgeClosed20 W e a b ab pos hn w.2 ω η
      ((traceTransportBasis W).vector v).property t ht
  intro A q P z i K d hs H hd l
  have diff (x : pdAffineIntersection W) : P.cover.both.f i x - P.cover.both.f l x ∈ K := by
    rw [H.ef,← H.atlas.target l i,← H.atlas.target l l]
    exact trace_path_eval_diff _ _ (H.atlas.zero l) (H.atlas.mem l i) _
  obtain ⟨y,⟨hy,ya,yb⟩,unique⟩ := env _ K d hd (P.cover.both.f i) (P.cover.both.f l) diff
  refine ⟨y,⟨hy,ya,yb,?_⟩,?_⟩
  · rw [H.ef,H.ei]
    exact ht _ K d hs y hy _ H.atlas i l (ya.trans (by rw [H.ef])) (yb.trans (by rw [H.ef]))
  · rintro x ⟨hx,xa,xb,_⟩
    exact unique x ⟨hx,xa,xb⟩
#print axioms pdModelFull20
end Q484.CrystalFull


