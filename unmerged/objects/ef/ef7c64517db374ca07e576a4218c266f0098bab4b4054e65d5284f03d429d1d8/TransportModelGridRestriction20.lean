import Q484.Crystal.TraceTransportPathScalarLocal
import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency true

theorem pdModelGridRestriction20 {R U V B C : Type u} [CommRing R] [CommRing U]
    [CommRing V] [CommRing B] [CommRing C] [Algebra R U] [Algebra R V]
    [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing C] [IsScalarTower R W.CoordinateRing C]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (y : B) [IsLocalization.Away y C]
    {I : Ideal U} {J : Ideal V} {h : DividedPowers I} {d : DividedPowers J}
    (F : U →ₐ[R] V) (hF : h.IsDPMorphism d F.toRingHom)
    {N : ℕ} {pos : 0 < N} {hu : (N : U) = 0} {hv : (N : V) = 0}
    {L M : Type u} {E : PrimitiveSystem R B U L} {G : PrimitiveSystem R C V M}
    (P : TraceChartSystem E I h pos hu) (Q : TraceChartSystem G J d pos hv)
    (i j : L) (k m : M)
    (hi : F.comp (E.f i) = (G.f k).comp (IsScalarTower.toAlgHom R B C))
    (hj : F.comp (E.f j) = (G.f m).comp (IsScalarTower.toAlgHom R B C))
    (ω : Ω[B⁄R]) :
    F (E.integral i j ω) = G.integral k m (KaehlerDifferential.map R R B C ω) := by
  rw [P.ef,Q.ef] at hi hj
  obtain ⟨s,hs,es⟩ := trace_path_scalar_eval F (P.atlas.ev i i)
  obtain ⟨t,ht,et⟩ := trace_path_scalar_eval F (P.atlas.ev i j)
  have hz : s (AdjoinRoot.root _) = 0 := by rw [hs,P.atlas.zero,map_zero]
  have hm : t (AdjoinRoot.root _) ∈ J := by
    rw [ht]
    exact hF.1 (Ideal.mem_map_of_mem _ (P.atlas.mem i j))
  let b := IsScalarTower.toAlgHom R B C
  let path := (traceTruncBase N F).comp (P.atlas.path i)
  have left (x : B) : s (path x) = Q.atlas.f k (b x) := by
    unfold path
    rw [AlgHom.comp_apply,es,P.atlas.target]
    exact DFunLike.congr_fun hi x
  have right (x : B) : t (path x) = Q.atlas.f m (b x) := by
    unfold path
    rw [AlgHom.comp_apply,et,P.atlas.target]
    exact DFunLike.congr_fun hj x
  let σ := (Algebra.ofId V (AdjoinRoot (X^N : V[X]))).comp s
  have hy : IsUnit (path y) := by
    apply trace_path_subst_isUnit σ
    rw [show σ (path y) = algebraMap V _ (s (path y)) from rfl,left]
    exact ((IsLocalization.Away.algebraMap_isUnit y : IsUnit (algebraMap B C y)).map
      (Q.atlas.f k)).map (algebraMap V _)
  let v : C →ₐ[R] AdjoinRoot (X^N : V[X]) := IsLocalization.Away.liftAlgHom y hy
  have sq : path = v.comp b := by
    apply AlgHom.ext
    intro x
    change path x = v (algebraMap B C x)
    simp [v]
  have ends (e : AdjoinRoot (X^N : V[X]) →ₐ[V] V) (a : M)
      (he : ∀ x, e (path x) = Q.atlas.f a (b x)) :
      (e.restrictScalars R).comp v = Q.atlas.f a := by
    apply IsLocalization.algHom_ext (Submonoid.powers y)
    change ((e.restrictScalars R).comp v).comp b = (Q.atlas.f a).comp b
    rw [AlgHom.comp_assoc,← sq]
    exact AlgHom.ext he
  have eq := trace_path_unique_local W C d pos hv v (Q.atlas.path k)
    s t (Q.atlas.ev k k) (Q.atlas.ev k m) hz hm (Q.atlas.zero k) (Q.atlas.mem k m)
    (fun z => by rw [Q.atlas.target]; exact DFunLike.congr_fun (ends s k left) z)
    (fun z => by rw [Q.atlas.target]; exact DFunLike.congr_fun (ends t m right) z)
  rw [P.ei,Q.ei]
  unfold TracePathAtlas.integral
  rw [trace_path_integral_restrict_base h d pos hu hv F (traceTruncBase N F) hF
    (trace_trunc_base_c N F) (trace_trunc_base_x N F) I.zero_mem (P.atlas.mem i j)
    (P.atlas.path i) v sq ω,map_zero,← ht,eq]

#print axioms pdModelGridRestriction20
end Q484.CrystalFull
