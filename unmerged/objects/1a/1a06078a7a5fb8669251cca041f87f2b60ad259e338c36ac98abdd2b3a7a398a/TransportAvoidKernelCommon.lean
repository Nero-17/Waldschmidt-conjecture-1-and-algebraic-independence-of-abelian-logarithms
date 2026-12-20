import Q484.CrystalFull.TransportAvoidKernelPoint
import Q484.CrystalFull.TransportAvoidKernelRestriction
import Q484.CrystalFull.TransportAvoidKernelSource
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 5500000
theorem transport_vertical_common (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B U : Type u} [CommRing B] [CommRing U] [Algebra B U] (ρ : B →+* k)
    (W : WeierstrassCurve.Affine B) [Algebra W.CoordinateRing U] [IsScalarTower B W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (S Y : Bool → U) (hx : S false = pdLocX W U) (hy : S true = pdLocY W U)
    (he : E = W.map ρ)
    (h : TraceChartAction ρ S Y E E β)
    {Z : Type u} [CommRing Z] [Algebra U Z] (r₀ : U) [IsLocalization.Away r₀ Z]
    (v₀ : Z →+* k) (vc : ∀ x, v₀ (algebraMap U Z (algebraMap B U x)) = ρ x)
    (c : B) (V : WeierstrassCurve.Affine k)
    (f : pdAffineIntersection V →ₐ[k] E.toAffine.FunctionField)
    (fx : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = traceGenericX E.toAffine)
    (fy : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) =
      traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField (ρ c))
    {L R X Y' : Type u} [CommRing L] [CommRing R] [CommRing X] [CommRing Y']
    [Algebra k X] [Algebra k Y']
    (l : V.CoordinateRing →ₐ[k] X) (r : pdInfinityRing V →ₐ[k] Y')
    (F : X →ₐ[k] E.toAffine.FunctionField) (H : Y' →ₐ[k] E.toAffine.FunctionField)
    (hF : Function.Injective F) (hH : Function.Injective H)
    (fl : ∀ x, F (l x) = p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) x)))
    (hr : ∀ x, H (r x) = p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x)))
    (g : L →+* X) (m : R →+* Y') (u : L →+* Z) (v : R →+* Z)
    (D : WeierstrassCurve.Affine B) [Algebra D.CoordinateRing L] [Algebra (pdInfinityRing D) R]
    (d₁ : D.CoordinateRing) (d₂ : pdInfinityRing D) [IsLocalization.Away d₁ L] [IsLocalization.Away d₂ R]
    (gc : ∀ x, F (g (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x))) =
      algebraMap k E.toAffine.FunctionField (ρ x))
    (mc : ∀ x, H (m (algebraMap (pdInfinityRing D) R (algebraMap B (pdInfinityRing D) x))) =
      algebraMap k E.toAffine.FunctionField (ρ x))
    (uc : ∀ x, u (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) =
      algebraMap U Z (algebraMap B U x))
    (vc' : ∀ x, v (algebraMap (pdInfinityRing D) R (algebraMap B (pdInfinityRing D) x)) =
      algebraMap U Z (algebraMap B U x))
    (gs : ∀ i, F (g (algebraMap D.CoordinateRing L (![traceFrobX D,traceFrobY D] i))) =
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (![traceFrobX V,traceFrobY V] i)))
    (ms : ∀ i, H (m (algebraMap (pdInfinityRing D) R (![traceFrobT D,traceFrobZ D] i))) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (![traceFrobT V,traceFrobZ V] i)))
    (us : u (algebraMap D.CoordinateRing L (traceFrobX D)) = algebraMap U Z (S false))
    (uy : u (algebraMap D.CoordinateRing L (traceFrobY D)) = algebraMap U Z (S true) - algebraMap U Z (algebraMap B U c))
    (vt : v (algebraMap (pdInfinityRing D) R (traceFrobT D)) =
      u (algebraMap D.CoordinateRing L (traceFrobX D)) * v (algebraMap (pdInfinityRing D) R (traceFrobZ D)))
    (vz : u (algebraMap D.CoordinateRing L (traceFrobY D)) * v (algebraMap (pdInfinityRing D) R (traceFrobZ D)) = 1)
    (s : Fin 2 → L) (w : Fin 2 → R)
    (x0 : u (s 0) = algebraMap U Z (Y false)) (y0 : u (s 1) = algebraMap U Z (Y true) - algebraMap U Z (algebraMap B U c))
    (t0 : v (w 0) = u (s 0) * v (w 1)) (z0 : u (s 1) * v (w 1) = 1) :
    (∀ i, g (s i) = l (![traceFrobX V,traceFrobY V] i)) ∧
    (∀ i, m (w i) = r (![traceFrobT V,traceFrobZ V] i)) := by
  obtain ⟨ho,j,hf,hs,_⟩ := transport_vertical_point E A β p hp ρ W d S Y hx hy he h r₀ v₀ vc
  have hid : tracePullEval A (AddMonoidHom.id E.toAffine.Point) (AlgHom.id k E.toAffine.FunctionField) :=
    trace_atlas_eval A
  have hsource : TraceOpenPullback S ρ S E E (AddMonoidHom.id E.toAffine.Point) := by
    filter_upwards [ho] with x hx'
    obtain ⟨ne,_,a,ha,ea,_⟩ := hx'
    exact ⟨ne,ne,a,ha,ea,ea⟩
  obtain ⟨ex,ey,et,ez⟩ := transport_vertical_transfer E A _ _ hid ρ W d S S hx hy hsource
    (algebraMap U Z) j hf hs c V f fx fy _ _ _ _ us uy vt vz
  have gu : ∀ x, F (g x) = j (u x) := by
    apply transport_vertical_source d₁ _ (transport_plane_affine D) F.toRingHom g j u
    · intro x
      exact (gc x).trans ((congrArg j (uc x)).trans (hf x)).symm
    · intro i
      refine (gs i).trans ?_
      fin_cases i
      · exact ex.symm
      · exact ey.symm
  have mv : ∀ x, H (m x) = j (v x) := by
    apply transport_vertical_source d₂ _ (transport_plane_infinity D) H.toRingHom m j v
    · intro x
      exact (mc x).trans ((congrArg j (vc' x)).trans (hf x)).symm
    · intro i
      refine (ms i).trans ?_
      fin_cases i
      · exact et.symm
      · exact ez.symm
  exact transport_vertical_restriction E A β p hp ρ W d S Y hx hy ho (algebraMap U Z) j hf hs
    c V f fx fy l r F H hF hH fl hr g m u v gu mv s w x0 y0 t0 z0
#print axioms transport_vertical_common
end Q484.Crystal
