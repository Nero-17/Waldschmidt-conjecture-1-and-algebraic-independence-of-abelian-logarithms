import Q484.CrystalFull.TransportAugmentedRead
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
universe u
variable {R B U D : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing D]
    [Algebra R B] [Algebra R U] [Algebra R D] [Algebra U D] [IsScalarTower R U D]
    {L : Type*} {N : ℕ} {E : PrimitiveSystem R B U L} {I : Ideal U}
    {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}

theorem transportMixedEdge (H : TraceChartSystem E I d pos hs) (k i j : L)
    (repr : D →ₗ[U] (ℕ →₀ U)) (φ : AdjoinRoot (X^N : U[X]) →ₐ[U] D)
    (ev : ∀ x : U, x ∈ I → D →ₐ[U] U)
    (hev : ∀ x hx, ev x hx (φ (AdjoinRoot.root _)) = x)
    (eval_repr : ∀ x hx z, pdEvaluate d x (repr z) = ev x hx z)
    (edgeD : (B →ₐ[R] D) → (B →ₐ[R] D) → D)
    (edge : (B →ₐ[R] U) → (B →ₐ[R] U) → U)
    (nat : ∀ x hx a b, ev x hx (edgeD a b) =
      edge (((ev x hx).restrictScalars R).comp a) (((ev x hx).restrictScalars R).comp b))
    (c : B) (diag : edge (E.f i) (E.f i) = E.f i c) :
    let f := repr (edgeD ((IsScalarTower.toAlgHom R U D).comp (E.f i))
      ((φ.restrictScalars R).comp (H.atlas.path k)))
    pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
    pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = edge (E.f i) (E.f j) := by
  intro f
  have endpoint (l : L) :
      pdEvaluate d (H.atlas.ev k l (AdjoinRoot.root _)) f = edge (E.f i) (E.f l) := by
    let ρ := ev _ (H.atlas.mem k l)
    have he : ρ.comp φ = H.atlas.ev k l := by
      ext
      exact hev _ (H.atlas.mem k l)
    have ha : (ρ.restrictScalars R).comp ((IsScalarTower.toAlgHom R U D).comp (E.f i)) =
        E.f i := by
      ext z
      exact ρ.commutes (E.f i z)
    have hb : (ρ.restrictScalars R).comp ((φ.restrictScalars R).comp (H.atlas.path k)) =
        E.f l := by
      ext z
      change (ρ.comp φ) (H.atlas.path k z) = E.f l z
      rw [he, H.atlas.target, H.ef]
    unfold f
    rw [eval_repr _ (H.atlas.mem k l), nat]
    exact congrArg₂ edge ha hb
  exact ⟨(endpoint i).trans diag, endpoint j⟩

#print axioms transportMixedEdge
end Q484.CrystalFull
