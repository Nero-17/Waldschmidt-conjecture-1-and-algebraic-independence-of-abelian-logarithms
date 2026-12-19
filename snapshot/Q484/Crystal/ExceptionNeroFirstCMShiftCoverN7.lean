import Q484.Crystal.ExceptionNeroFirstCMShiftAffineN7
import Q484.Crystal.TraceTransportSmallCover
namespace Q484.Crystal.NeroFirstCopy
open Polynomial KaehlerDifferential
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftOverlap {R : Type} [CommRing R]
    (W : WeierstrassCurve.Affine R)
    (f : W.CoordinateRing →ₐ[R] W.CoordinateRing)
    (hy : f (traceFrobY W) = traceFrobY W) :
    let i := IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)
    ∃ h : pdAffineIntersection W →ₐ[R] pdAffineIntersection W,
      h.comp i = i.comp f := by
  intro i
  have hu : IsUnit ((i.comp f) (traceFrobY W)) := by
    rw [AlgHom.comp_apply, hy]
    exact IsLocalization.map_units (pdAffineIntersection W)
      (⟨traceFrobY W, 1, pow_one _⟩ : Submonoid.powers (traceFrobY W))
  let h : pdAffineIntersection W →ₐ[R] pdAffineIntersection W :=
    IsLocalization.Away.liftAlgHom (traceFrobY W) hu
  refine ⟨h, ?_⟩
  apply AlgHom.ext
  intro x
  change h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = (i.comp f) x
  simp [h]

theorem firstCMShiftRight {R : Type} [CommRing R] (W : WeierstrassCurve.Affine R)
    (u : R) (f : W.CoordinateRing →ₐ[R] W.CoordinateRing)
    (g : pdInfinityRing W →ₐ[R] pdInfinityRing W)
    (h : pdAffineIntersection W →ₐ[R] pdAffineIntersection W)
    (hf : h.comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)) =
      (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)).comp f)
    (hx : f (traceFrobX W) = algebraMap R W.CoordinateRing u * (traceFrobX W + 1))
    (hy : f (traceFrobY W) = traceFrobY W)
    (ht : g (traceFrobT W) = algebraMap R (pdInfinityRing W) u * (traceFrobT W + traceFrobZ W))
    (hz : g (traceFrobZ W) = traceFrobZ W) :
    h.comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)) =
      (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)).comp g := by
  let l := IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)
  let r := IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)
  have hl (a : W.CoordinateRing) : h (l a) = l (f a) := DFunLike.congr_fun hf a
  have ct : r (traceFrobT W) = l (traceFrobX W) * r (traceFrobZ W) :=
    (trace_transport_overlap_coordinates W).1
  have cz : l (traceFrobY W) * r (traceFrobZ W) = 1 :=
    (trace_transport_overlap_coordinates W).2
  have fixed : h (r (traceFrobZ W)) = r (traceFrobZ W) := by
    have e := congrArg h cz
    rw [map_mul,hl,hy,map_one] at e
    exact (show IsUnit (l (traceFrobY W)) from ⟨⟨l (traceFrobY W),r (traceFrobZ W),cz,(mul_comm _ _).trans cz⟩,rfl⟩).mul_left_cancel (e.trans cz.symm)
  have et : (h.comp r) (traceFrobT W) = (r.comp g) (traceFrobT W) := by
    change h (r (traceFrobT W)) = r (g (traceFrobT W))
    rw [ct,map_mul,hl,hx,fixed,ht]
    simp only [map_mul,map_add,map_one,AlgHom.commutes,ct]
    ring
  have ez : (h.comp r) (traceFrobZ W) = (r.comp g) (traceFrobZ W) := by
    change h (r (traceFrobZ W)) = r (g (traceFrobZ W))
    rw [fixed,hz]
  exact AdjoinRoot.algHom_ext' (Polynomial.algHom_ext et) ez

theorem firstCMShiftCover {R : Type} [CommRing R] (ζ : R) (hz : ζ^2+ζ+1=0)
    [good : (firstCMCurve ζ).IsElliptic] :
    let W := firstCMCurve ζ
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Unit Unit (Unit ⊕ Unit),
      (∀ x y, P.left.pull () (x • D R W.CoordinateRing y) =
        P.left.f () x • D R W.CoordinateRing (P.left.f () y)) ∧
      P.left.f () (traceFrobX W) = algebraMap R W.CoordinateRing (ζ^2) * (traceFrobX W+1) ∧
      P.left.f () (traceFrobY W) = traceFrobY W ∧
      P.right.f () (traceFrobT W) = algebraMap R (pdInfinityRing W) (ζ^2) * (traceFrobT W + traceFrobZ W) ∧
      P.right.f () (traceFrobZ W) = traceFrobZ W := by
  intro W
  have hu : (ζ^2)^2+ζ^2+1=0 := by linear_combination (ζ^2-ζ+1)*hz
  obtain ⟨f,hx,hy⟩ := firstCMShiftAffine W (ζ^2) hu rfl rfl rfl
  have hi : pdInfinityEq W (traceFrobT W) (traceFrobZ W) = 0 := by
    rw [← pdInfinity_eval]
    have e : AdjoinRoot.ofAlgHom R (pdInfinityPolynomial W) = aeval (traceFrobT W) :=
      Polynomial.algHom_ext (aeval_X _).symm
    rw [← e]
    exact AdjoinRoot.eval₂_root (pdInfinityPolynomial W)
  obtain ⟨g,ht,hz'⟩ := firstCMShiftInfinity ζ hz (traceFrobT W) (traceFrobZ W) hi
  obtain ⟨h,hf⟩ := firstCMShiftOverlap W f hy
  have hg := firstCMShiftRight W (ζ^2) f g h hf hx hy ht hz'
  obtain ⟨P⟩ := trace_transport_small_cover W W 0 (by simp)
    (fun _ : Unit => f) (fun _ : Unit => g) (fun _ => h)
    (fun _ a => DFunLike.congr_fun hf a) (fun _ a => DFunLike.congr_fun hg a)
    (by intros; simp) (by intros; simp) (by intros; simp)
  refine ⟨P.cover,?_⟩
  rw [P.cover_left_f,P.cover_right_f]
  exact ⟨P.left.pull_pair (),hx,hy,ht,hz'⟩
#print axioms firstCMShiftCover
end Q484.Crystal.NeroFirstCopy