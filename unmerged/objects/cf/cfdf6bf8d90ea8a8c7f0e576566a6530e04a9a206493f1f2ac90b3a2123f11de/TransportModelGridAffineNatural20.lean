import Q484.Crystal.TraceTransportPathUniqueU
import Q484.Crystal.TraceTransportPathScalarLocal
import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency true

theorem pdModelGridAffineNatural20 {R U V : Type u} [CommRing R] [CommRing U]
    [CommRing V] [Algebra R U] [Algebra R V]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {I : Ideal U} {J : Ideal V} {h : DividedPowers I} {d : DividedPowers J}
    (F : U →ₐ[R] V) (hF : h.IsDPMorphism d F.toRingHom)
    {N : ℕ} {pos : 0 < N} {hu : (N : U) = 0} {hv : (N : V) = 0}
    {L M : Type u} {E : PrimitiveSystem R W.CoordinateRing U L}
    {G : PrimitiveSystem R W.CoordinateRing V M}
    (P : TraceChartSystem E I h pos hu) (Q : TraceChartSystem G J d pos hv)
    (i j : L) (k m : M)
    (hi : F.comp (E.f i) = G.f k) (hj : F.comp (E.f j) = G.f m)
    (ω : Ω[W.CoordinateRing⁄R]) :
    F (E.integral i j ω) = G.integral k m ω := by
  rw [P.ef,Q.ef] at hi hj
  obtain ⟨s,hs,es⟩ := trace_path_scalar_eval F (P.atlas.ev i i)
  obtain ⟨t,ht,et⟩ := trace_path_scalar_eval F (P.atlas.ev i j)
  have hz : s (AdjoinRoot.root _) = 0 := by rw [hs,P.atlas.zero,map_zero]
  have hm : t (AdjoinRoot.root _) ∈ J := by
    rw [ht]
    exact hF.1 (Ideal.mem_map_of_mem _ (P.atlas.mem i j))
  have eq := trace_path_unique_u W d pos hv ((traceTruncBase N F).comp (P.atlas.path i))
    (Q.atlas.path k) s t (Q.atlas.ev k k) (Q.atlas.ev k m) hz hm (Q.atlas.zero k) (Q.atlas.mem k m)
    (fun x => by rw [AlgHom.comp_apply,es,P.atlas.target,Q.atlas.target]; exact DFunLike.congr_fun hi x)
    (fun x => by rw [AlgHom.comp_apply,et,P.atlas.target,Q.atlas.target]; exact DFunLike.congr_fun hj x)
  rw [P.ei,Q.ei]
  unfold TracePathAtlas.integral
  rw [trace_path_integral_base h d pos hu hv F (traceTruncBase N F) hF
    (trace_trunc_base_c N F) (trace_trunc_base_x N F) I.zero_mem (P.atlas.mem i j)
    (P.atlas.path i) ω,map_zero,← ht,eq]
#print axioms pdModelGridAffineNatural20
end Q484.CrystalFull
