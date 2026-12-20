import Q484.CrystalFull.TransportFreeEvalDP20
import Q484.CrystalFull.TransportFreeEnvelopePD19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
variable {R B U D : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing D]
    [Algebra R B] [Algebra R U] [Algebra R D] {L : Type u} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}
    {J : Ideal D}

theorem freeEnvelopeActual20 (H : TraceChartSystem E I d pos hs) (k i j : L)
    (g : DividedPowers J) (a b : B →ₐ[R] D)
    (p : D →ₐ[R] DividedPowerAlgebra U U)
    (ha : p.comp a = (IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (hb : p.comp b = ((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (uni : ∀ f q : D →ₐ[R] U, g.IsDPMorphism d f.toRingHom → g.IsDPMorphism d q.toRingHom →
      f.comp a = q.comp a → f.comp b = q.comp b → f = q)
    (x y : D →ₐ[R] U) (hx : g.IsDPMorphism d x.toRingHom) (hy : g.IsDPMorphism d y.toRingHom)
    (xi : x.comp a = E.f i) (xi' : x.comp b = E.f i)
    (yi : y.comp a = E.f i) (yj : y.comp b = E.f j)
    (hp : g.IsDPMorphism (freeDivided20 d) p.toRingHom)
    (z : D) (c : B) (ω η : Ω[B⁄R]) (hdiag : x z = E.f i c)
    (hc : KaehlerDifferential.D R D z + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R g) :
    ∃ f : ℕ →₀ U,
      pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = y z := by
  refine freeEnvelopePDRead19 H k i j g a b p ha hb uni x y hx hy xi xi' yi yj
    (DividedPowers.IsDPMorphism.comp d (freeEval_isDP20 d _ (H.atlas.mem k i)) hp)
    (DividedPowers.IsDPMorphism.comp d (freeEval_isDP20 d _ (H.atlas.mem k j)) hp)
    z c ω η hdiag ?_ hc
  intro t ht n
  have hh : (freePDFlow d).ε (p t) ∈ I := hp.ideal_comp (Ideal.mem_map_of_mem p.toRingHom ht)
  have eq (m : ℕ) : p (g.dpow m t) = (freeDivided20 d).dpow m (p t) :=
    hp.map_dpow ht
  rw [eq,eq]
  exact (freePDFlow d).divided_deriv d hh n
#print axioms freeEnvelopeActual20
end Q484.CrystalFull
