import Q484.CrystalFull.TransportTorsorEndpoint21
import Q484.CrystalFull.TransportFreeEnvelopeUniversal20
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
variable {R B U D : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing D]
    [Algebra R B] [Algebra R U] [Algebra R D] {L : Type u} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}
    {J : Ideal D}

theorem torsorEval21 (H : TraceChartSystem E I d pos hs) (k i j : L)
    (g : DividedPowers J) (a b : B →ₐ[R] D)
    {K : Ideal R} (r : DividedPowers K) (base : r.IsDPMorphism d (algebraMap R U))
    (env : ∀ (S : Type u) [CommRing S] [Algebra R S] (M : Ideal S) (e : DividedPowers M),
      r.IsDPMorphism e (algebraMap R S) → ∀ l q : B →ₐ[R] S, (∀ t, l t - q t ∈ M) →
        ∃! h : D →ₐ[R] S, g.IsDPMorphism e h.toRingHom ∧ h.comp a = l ∧ h.comp b = q)
    (ab : ∀ t, a t - b t ∈ J)
    (x y : D →ₐ[R] U) (hx : g.IsDPMorphism d x.toRingHom) (hy : g.IsDPMorphism d y.toRingHom)
    (xi : x.comp a = E.f i) (xi' : x.comp b = E.f i)
    (yi : y.comp a = E.f i) (yj : y.comp b = E.f j)
    (z : D) (c : B) (ω η : Ω[B⁄R]) (hdiag : x z = E.f i c)
    (hc : KaehlerDifferential.D R D z + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R g) :
    y z = E.f i c - E.integral i j ω := by
  obtain ⟨f,df,fi,fj⟩ := freeEnvelopeUniversal20 H k i j g a b r base env ab
    x y hx hy xi xi' yi yj z c ω η hdiag hc
  exact fj.symm.trans (torsorEndpoint21 H k i j ω f (E.f i c) df fi)

#print axioms torsorEval21
end Q484.CrystalFull
