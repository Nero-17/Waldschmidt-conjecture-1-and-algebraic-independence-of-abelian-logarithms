import Q484.CrystalFull.TransportAvoidKernelTransfer
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2800000
theorem transport_vertical_restriction (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B U : Type u} [CommRing B] [CommRing U] [Algebra B U] (ρ : B →+* k)
    (W : WeierstrassCurve.Affine B) [Algebra W.CoordinateRing U] [IsScalarTower B W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (S Y : Bool → U) (hx : S false = pdLocX W U) (hy : S true = pdLocY W U)
    (h : TraceOpenPullback S ρ Y E E β)
    {Z : Type u} [CommRing Z] (a : U →+* Z)
    (j : Z →+* E.toAffine.FunctionField)
    (hf : ∀ b, j (a (algebraMap B U b)) = algebraMap k E.toAffine.FunctionField (ρ b))
    (hs : ∀ b, j (a (S b)) = traceFormulaCoords E.toAffine b)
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
    (gu : ∀ x, F (g x) = j (u x)) (mv : ∀ x, H (m x) = j (v x))
    (s : Fin 2 → L) (w : Fin 2 → R)
    (x0 : u (s 0) = a (Y false)) (y0 : u (s 1) = a (Y true) - a (algebraMap B U c))
    (t0 : v (w 0) = u (s 0) * v (w 1)) (z0 : u (s 1) * v (w 1) = 1) :
    (∀ i, g (s i) = l (![traceFrobX V,traceFrobY V] i)) ∧
    (∀ i, m (w i) = r (![traceFrobT V,traceFrobZ V] i)) := by
  obtain ⟨ex,ey,et,ez⟩ := transport_vertical_transfer E A β p hp ρ W d S Y hx hy h a j hf hs
    c V f fx fy _ _ _ _ x0 y0 t0 z0
  constructor
  · intro i
    apply hF
    rw [gu,fl]
    fin_cases i
    · exact ex
    · exact ey
  · intro i
    apply hH
    rw [mv,hr]
    fin_cases i
    · exact et
    · exact ez
#print axioms transport_vertical_restriction
end Q484.Crystal
