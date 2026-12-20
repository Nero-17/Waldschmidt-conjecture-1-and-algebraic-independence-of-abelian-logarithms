import Q484.CrystalFull.TransportTorsorModel21
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 2200000

theorem torsorChangeAtlas21 {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {N : ℕ} {pos : 0 < N} {hs : (N : S) = 0} {ht : (N : T) = 0}
    {K : Ideal S} {d : DividedPowers K} {M : Ideal T} {e : DividedPowers M}
    {L J : Type u} {E : PrimitiveSystem R (pdAffineIntersection W) S L}
    {P : PrimitiveSystem R (pdAffineIntersection W) T J}
    (H : TraceChartSystem E K d pos hs) (G : TraceChartSystem P M e pos ht)
    (ρ : S →ₐ[R] T) (hρ : d.IsDPMorphism e ρ.toRingHom)
    (i j : L) (k l : J) (hi : ρ.comp (E.f i) = P.f k) (hj : ρ.comp (E.f j) = P.f l)
    (v : R × R) :
    ρ (-torsorMixed21 W E v (false,i) (true,j)) = -torsorMixed21 W P v (false,k) (true,l) := by
  have diff (x : pdAffineIntersection W) : E.f i x - E.f j x ∈ K := by
    rw [H.ef,← H.atlas.target j i,← H.atlas.target j j]
    exact trace_path_eval_diff _ _ (H.atlas.zero j) (H.atlas.mem j i) _
  let w := ((traceTransportBasis W).vector v).val
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) w.1.2
  obtain ⟨t,h⟩ := pdUniversalEdge20 W (pdAffineIntersection W) d (E.f i) (E.f j) diff pos hs w.2 ω
  have hid : d.IsDPMorphism d (AlgHom.id R S).toRingHom :=
    ⟨Ideal.map_le_iff_le_comap.mpr (fun _ hx => hx),fun {_} _ _ => rfl⟩
  have first : t = -torsorMixed21 W E v (false,i) (true,j) := by
    rw [(torsorMixedRead21 W E v i j).2.1,H.ef,H.ei]
    exact h S K d hs (AlgHom.id R S) hid L H.atlas i j
      (by rw [H.ef]; rfl) (by rw [H.ef]; rfl)
  rw [← first,(torsorMixedRead21 W P v k l).2.1,G.ef,G.ei]
  exact h T M e ht ρ hρ J G.atlas k l (hi.trans (by rw [G.ef])) (hj.trans (by rw [G.ef]))
#print axioms torsorChangeAtlas21
end Q484.CrystalFull

