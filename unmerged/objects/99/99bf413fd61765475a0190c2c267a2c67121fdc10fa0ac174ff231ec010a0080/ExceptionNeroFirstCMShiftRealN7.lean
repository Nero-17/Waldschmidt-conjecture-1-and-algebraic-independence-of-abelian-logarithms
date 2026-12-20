import Q484.Crystal.ExceptionNeroFirstCMShiftCoverN7
import Q484.Crystal.TraceTransportSmallBase
namespace Q484.Crystal.NeroFirstCopy
open Polynomial KaehlerDifferential
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftReal {R : Type} [CommRing R] (ζ : R) (hz : ζ^2+ζ+1=0)
    [good : (firstCMCurve ζ).IsElliptic] :
    let W := firstCMCurve ζ
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Unit Unit (Unit ⊕ Unit),
      (∀ x y, P.left.pull () (x • D R W.CoordinateRing y) =
        P.left.f () x • D R W.CoordinateRing (P.left.f () y)) ∧
      P.left.f () (traceFrobX W) = algebraMap R W.CoordinateRing (ζ^2) * (traceFrobX W+1) ∧
      P.left.f () (traceFrobY W) = traceFrobY W ∧
      P.right.f () (traceFrobT W) = algebraMap R (pdInfinityRing W) (ζ^2) * (traceFrobT W + traceFrobZ W) ∧
      P.right.f () (traceFrobZ W) = traceFrobZ W ∧
      (∀ x y, P.right.pull () (x • D R (pdInfinityRing W) y) =
        P.right.f () x • D R (pdInfinityRing W) (P.right.f () y)) ∧
      (∀ x y, P.both.integral (P.l ()) (P.r ()) (x • D R (pdAffineIntersection W) y) =
        P.both.f (P.l ()) x * (P.both.f (P.r ()) y - P.both.f (P.l ()) y)) := by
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
  rw [P.cover_left_f,P.cover_right_f,P.cover_both_f]
  exact ⟨P.left.pull_pair (),hx,hy,ht,hz',P.right.pull_pair (),P.both.integral_pair _ _⟩
#print axioms firstCMShiftReal
end Q484.Crystal.NeroFirstCopy
