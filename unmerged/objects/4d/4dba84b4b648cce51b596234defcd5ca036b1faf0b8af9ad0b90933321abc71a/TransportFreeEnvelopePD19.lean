import Q484.CrystalFull.TransportFreePDClosed19
import Q484.CrystalFull.TransportFreeEndpoint19
import Q484.CrystalFull.TransportFreeClosed19
import Q484.CrystalFull.TransportFreeUniversal19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
variable {R B U D : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing D]
    [Algebra R B] [Algebra R U] [Algebra R D] {L : Type u} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}
    {J : Ideal D}

theorem freeEnvelopePDRead19 (H : TraceChartSystem E I d pos hs) (k i j : L)
    (g : DividedPowers J) (a b : B →ₐ[R] D)
    (p : D →ₐ[R] DividedPowerAlgebra U U)
    (ha : p.comp a = (IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (hb : p.comp b = ((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (uni : ∀ f q : D →ₐ[R] U, g.IsDPMorphism d f.toRingHom → g.IsDPMorphism d q.toRingHom →
      f.comp a = q.comp a → f.comp b = q.comp b → f = q)
    (x y : D →ₐ[R] U) (hx : g.IsDPMorphism d x.toRingHom) (hy : g.IsDPMorphism d y.toRingHom)
    (xi : x.comp a = E.f i) (xi' : x.comp b = E.f i)
    (yi : y.comp a = E.f i) (yj : y.comp b = E.f j)
    (hi : g.IsDPMorphism d ((freeEval d _ (H.atlas.mem k i)).toRingHom.comp p.toRingHom))
    (hj : g.IsDPMorphism d ((freeEval d _ (H.atlas.mem k j)).toRingHom.comp p.toRingHom)) 
    (z : D) (c : B) (ω η : Ω[B⁄R]) (hdiag : x z = E.f i c)
    (hd : ∀ t ∈ J, ∀ n : ℕ, (transportFreeDerivative U).choose (p (g.dpow (n+1) t)) =
      p (g.dpow n t) * (transportFreeDerivative U).choose (p t))
    (hc : KaehlerDifferential.D R D z + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R g) :
    ∃ f : ℕ →₀ U,
      pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = y z := by
  obtain ⟨u,v⟩ := freeUniversalValuesComp H k i j g a b p ha hb uni x y hx hy
    xi xi' yi yj hi hj z
  exact freeEndpointRead H k i j c ω (p z) (y z) (u.trans hdiag) v
    (freeEndpointClosedAlong H k i p a b ha hb z ω η
      (freePDRelationsKill g ((transportFreeDerivative U).choose.restrictScalars R) p hd _ _ hc))
#print axioms freeEnvelopePDRead19
end Q484.CrystalFull


