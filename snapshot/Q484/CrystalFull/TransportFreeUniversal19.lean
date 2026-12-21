import Q484.CrystalFull.TransportFreeSquare19
namespace Q484.CrystalFull
open Q484.Crystal Polynomial
universe u
variable {R B U D : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing D]
    [Algebra R B] [Algebra R U] [Algebra R D] {L : Type*} {N : ℕ} {E : PrimitiveSystem R B U L}
    {I : Ideal U} {d : DividedPowers I} {pos : 0 < N} {hs : (N : U) = 0}
    {J : Ideal D} {K : Ideal (DividedPowerAlgebra U U)}

theorem freeUniversalValuesComp (H : TraceChartSystem E I d pos hs) (k i j : L)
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
    (hj : g.IsDPMorphism d ((freeEval d _ (H.atlas.mem k j)).toRingHom.comp p.toRingHom)) :
    ∀ z : D, freeEval d _ (H.atlas.mem k i) (p z) = x z ∧
      freeEval d _ (H.atlas.mem k j) (p z) = y z := by
  have endpoint (l : L) (q : D →ₐ[R] U) (hq : g.IsDPMorphism d q.toRingHom)
      (qa : q.comp a = E.f i) (qb : q.comp b = E.f l)
      (hl : g.IsDPMorphism d ((freeEval d _ (H.atlas.mem k l)).toRingHom.comp p.toRingHom)) :
      ((freeEval d _ (H.atlas.mem k l)).restrictScalars R).comp p = q := by
    obtain ⟨left, right⟩ := freeEndpointSquare H k i l
    refine uni _ _ hl hq ?_ ?_
    · change ((freeEval d _ (H.atlas.mem k l)).restrictScalars R).comp (p.comp a) = q.comp a
      rw [ha, qa, left]
    · change ((freeEval d _ (H.atlas.mem k l)).restrictScalars R).comp (p.comp b) = q.comp b
      rw [hb, qb, right]
  intro z
  exact ⟨DFunLike.congr_fun (endpoint i x hx xi xi' hi) z,
    DFunLike.congr_fun (endpoint j y hy yi yj hj) z⟩

theorem freeUniversalValues (H : TraceChartSystem E I d pos hs) (k i j : L)
    (g : DividedPowers J) (h : DividedPowers K) (a b : B →ₐ[R] D)
    (p : D →ₐ[R] DividedPowerAlgebra U U) (hp : g.IsDPMorphism h p.toRingHom)
    (ha : p.comp a = (IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (hb : p.comp b = ((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (uni : ∀ f q : D →ₐ[R] U, g.IsDPMorphism d f.toRingHom → g.IsDPMorphism d q.toRingHom →
      f.comp a = q.comp a → f.comp b = q.comp b → f = q)
    (x y : D →ₐ[R] U) (hx : g.IsDPMorphism d x.toRingHom) (hy : g.IsDPMorphism d y.toRingHom)
    (xi : x.comp a = E.f i) (xi' : x.comp b = E.f i)
    (yi : y.comp a = E.f i) (yj : y.comp b = E.f j)
    (hi : h.IsDPMorphism d (freeEval d _ (H.atlas.mem k i)).toRingHom)
    (hj : h.IsDPMorphism d (freeEval d _ (H.atlas.mem k j)).toRingHom) :
    ∀ z : D, freeEval d _ (H.atlas.mem k i) (p z) = x z ∧
      freeEval d _ (H.atlas.mem k j) (p z) = y z :=
  freeUniversalValuesComp H k i j g a b p ha hb uni x y hx hy xi xi' yi yj
    (DividedPowers.IsDPMorphism.comp d hi hp) (DividedPowers.IsDPMorphism.comp d hj hp)

#print axioms freeUniversalValuesComp
#print axioms freeUniversalValues
end Q484.CrystalFull
