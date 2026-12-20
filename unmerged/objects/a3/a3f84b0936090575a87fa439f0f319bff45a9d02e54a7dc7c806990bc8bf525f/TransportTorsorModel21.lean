import Q484.CrystalFull.TransportModelEdge20
import Q484.CrystalFull.TransportModelEnvelope20
import Q484.CrystalFull.TransportTorsorMixed21
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
theorem torsorModelMixed21 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D)
      (J : Ideal D) (e : DividedPowers J) (a b : pdAffineIntersection W →ₐ[R] D),
      g.IsDPMorphism e (algebraMap R D) ∧ (∀ z, a z - b z ∈ J) ∧
      ∀ v : R × R, ∃ t : D,
      ∀ (S : Type u) [CommRing S] [Algebra R S] (L : Type u)
        (E : PrimitiveSystem R (pdAffineIntersection W) S L)
        (K : Ideal S) (d : DividedPowers K) (hs : (N : S) = 0)
        (H : TraceChartSystem E K d pos hs),
        g.IsDPMorphism d (algebraMap R S) →
        ∀ i j, ∃! y : D →ₐ[R] S,
          e.IsDPMorphism d y.toRingHom ∧ y.comp a = E.f i ∧
          y.comp b = E.f j ∧ y t = -torsorMixed21 W E v (false,i) (true,j) := by
  obtain ⟨D,hD,hA,J,e,a,b,base,ab,env⟩ := pdDiagonalEnvelope20 g (pdAffineIntersection W)
  letI := hD
  letI := hA
  have hn : (N : D) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R D) hN
  refine ⟨D,hD,hA,J,e,a,b,base,ab,?_⟩
  intro v
  let w := ((traceTransportBasis W).vector v).val
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) w.1.2
  obtain ⟨t,ht⟩ := pdUniversalEdge20 W (pdAffineIntersection W) e a b ab pos hn w.2 ω
  refine ⟨t,?_⟩
  intro S _ _ L E K d hs H hd i j
  have diff (x : pdAffineIntersection W) : E.f i x - E.f j x ∈ K := by
    rw [H.ef,← H.atlas.target j i,← H.atlas.target j j]
    exact trace_path_eval_diff _ _ (H.atlas.zero j) (H.atlas.mem j i) _
  obtain ⟨y,⟨hy,ya,yb⟩,unique⟩ := env _ K d hd (E.f i) (E.f j) diff
  refine ⟨y,⟨hy,ya,yb,?_⟩,?_⟩
  · rw [(torsorMixedRead21 W E v i j).2.1,H.ef,H.ei]
    exact ht _ K d hs y hy _ H.atlas i j (ya.trans (by rw [H.ef])) (yb.trans (by rw [H.ef]))
  · rintro x ⟨hx,xa,xb,_⟩
    exact unique x ⟨hx,xa,xb⟩
#print axioms torsorModelMixed21
end Q484.CrystalFull
