import Q484.CrystalFull.TransportFreeEnvelopeActual20
import Q484.CrystalFull.TransportFreeDiagonal19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
variable {R B U D : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing D]
    [Algebra R B] [Algebra R U] [Algebra R D] {L : Type u} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}
    {J : Ideal D}

theorem freeEnvelopeUniversal20 (H : TraceChartSystem E I d pos hs) (k i j : L)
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
    ∃ f : ℕ →₀ U,
      pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = y z := by
  have hbase : r.IsDPMorphism (freeDivided20 d) (algebraMap R (DividedPowerAlgebra U U)) := by
    rw [IsScalarTower.algebraMap_eq R U (DividedPowerAlgebra U U)]
    exact DividedPowers.IsDPMorphism.comp _ (freeBase_isDP20 d) base
  obtain ⟨p,⟨hp,ha,hb⟩,_⟩ := env _ _ (freeDivided20 d) hbase
    ((IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (fun t => freePathDiagonal H k i t)
  refine freeEnvelopeActual20 H k i j g a b p ha hb ?_ x y hx hy xi xi' yi yj hp z c ω η hdiag hc
  intro f q hf hq e₁ e₂
  have mem (t : B) : (f.comp a) t - (f.comp b) t ∈ I := by
    change f (a t) - f (b t) ∈ I
    rw [← map_sub]
    exact hf.ideal_comp (Ideal.mem_map_of_mem f.toRingHom (ab t))
  exact (env U I d base (f.comp a) (f.comp b) mem).unique
    ⟨hf,rfl,rfl⟩ ⟨hq,e₁.symm,e₂.symm⟩
#print axioms freeEnvelopeUniversal20
end Q484.CrystalFull
