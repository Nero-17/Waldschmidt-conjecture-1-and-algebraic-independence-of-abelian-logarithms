import Q484.Crystal.TraceTransportPathTriangleLocal
import Q484.Crystal.TraceTransportPathScalarLocal
import Q484.CrystalFull.TransportFreeClosed19
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 2200000
theorem pdUniversalEdge20 {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (C : Type u) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    {J : Ideal D} (e : DividedPowers J) (a b : C →ₐ[R] D) (ab : ∀ x, a x - b x ∈ J)
    {N : ℕ} (pos : 0 < N) (hN : (N : D) = 0) (c : C) (ω : Ω[C⁄R]) :
    ∃ t : D, ∀ (U : Type u) [CommRing U] [Algebra R U] (K : Ideal U)
      (d : DividedPowers K) (hs : (N : U) = 0) (F : D →ₐ[R] U), e.IsDPMorphism d F.toRingHom →
      ∀ (L : Type u) (Q : TracePathAtlas R U C K N L) (i j : L),
        F.comp a = Q.f i → F.comp b = Q.f j → F t = Q.f i c - Q.integral d pos hs i j ω := by
  let f : Bool → C →ₐ[R] D := fun k => if k then b else a
  have diff (i j : Bool) (x : C) : f i x - f j x ∈ J := by
    cases i <;> cases j <;> simp only [f,Bool.false_eq_true,↓reduceIte,sub_self]
    · exact J.zero_mem
    · exact ab x
    · simpa only [neg_sub] using J.neg_mem (ab x)
    · exact J.zero_mem
  obtain ⟨P,hP⟩ := trace_path_local_atlas W C e pos hN f diff
  refine ⟨a c - P.integral e pos hN false true ω,?_⟩
  intro U hU hR K d hs F hF L Q i j ha hb
  rw [map_sub,show F (a c) = Q.f i c from DFunLike.congr_fun ha c]
  apply congrArg (Q.f i c - ·)
  refine kahler_add_ext (F.toLinearMap.comp (P.integral e pos hN false true))
    (Q.integral d pos hs i j) ?_ ω
  intro x y
  have start (z : C) : F (P.ev false false (P.path false z)) = Q.ev i i (Q.path i z) := by
    rw [P.target,Q.target,hP]
    exact DFunLike.congr_fun ha z
  have finish (z : C) : F (P.ev false true (P.path false z)) = Q.ev i j (Q.path i z) := by
    rw [P.target,Q.target,hP]
    exact DFunLike.congr_fun hb z
  exact (trace_path_scalar_local (R' := R) W C e d pos hN hs F hF (AlgHom.id R C)
    (P.path false) (Q.path i) (P.ev false false) (P.ev false true) (Q.ev i i) (Q.ev i j)
    (P.zero false) (P.mem false true) (Q.zero i) (Q.mem i j) start finish x y).symm
#print axioms pdUniversalEdge20
end Q484.CrystalFull
