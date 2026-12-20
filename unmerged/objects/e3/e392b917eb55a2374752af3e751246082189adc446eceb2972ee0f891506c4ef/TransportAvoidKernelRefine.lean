import Q484.CrystalFull.TransportAvoidKernelChart
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2800000
theorem transport_vertical_refine (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B U : Type u} [CommRing B] [CommRing U] [Algebra B U] (ρ : B →+* k)
    (W : WeierstrassCurve.Affine B) [Algebra W.CoordinateRing U] [IsScalarTower B W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (S Y : Bool → U) (hx : S false = pdLocX W U) (hy : S true = pdLocY W U)
    (he : E = W.map ρ)
    (D : MvPolynomial Bool B) (hd : d = aeval (traceRingCoords W) D)
    (t : E.toAffine.Point) (ht : t ≠ 0)
    (htd : eval (affineCoords E.toAffine t) (MvPolynomial.map ρ D) ≠ 0)
    (h : TraceChartAction ρ S Y E E β)
    {Z : Type u} [CommRing Z] [Algebra U Z] (r : U) [IsLocalization.Away r Z]
    (t' : E.toAffine.Point) (e : U →+* k) (ec : ∀ x, e (algebraMap B U x) = ρ x)
    (es : e ∘ S = affineCoords E.toAffine t') (nt' : t' ≠ 0) (er : e r ≠ 0) :
    ∃ j : Z →+* E.toAffine.FunctionField,
      (∀ b, j (algebraMap U Z (algebraMap B U b)) = algebraMap k E.toAffine.FunctionField (ρ b)) ∧
      (∀ b, j (algebraMap U Z (S b)) = traceFormulaCoords E.toAffine b) ∧
      ∀ b, j (algebraMap U Z (Y b)) = p (traceFormulaCoords E.toAffine b) := by
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  obtain ⟨F,hF,fs,fy⟩ := transport_vertical_chart E A β p hp ρ W d S Y hx hy he D hd t ht htd h
  obtain ⟨P,Q,hQ,hP⟩ := traceLocalizationGen W U d S hx hy r
  have ep : eval (affineCoords E.toAffine t') (MvPolynomial.map ρ P) ≠ 0 := by
    rw [eval_map]
    have eq := congrArg e hP
    rw [map_mul,trace_eval_chart _ ρ e ec,trace_eval_chart _ ρ e ec,es] at eq
    have en := ((hQ.map e).ne_zero)
    rw [trace_eval_chart _ ρ e ec,es] at en
    exact fun hz => mul_ne_zero er en (eq.trans hz)
  have nr : F r ≠ 0 := by
    intro hz
    have eq := congrArg F hP
    rw [map_mul,hz,zero_mul,trace_eval_chart S ((algebraMap k E.toAffine.FunctionField).comp ρ) F hF,fs] at eq
    have z : aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ρ P) = 0 := by
      rw [aeval_def,eval₂_map]
      exact eq.symm
    obtain ⟨x,hx',ex⟩ := ((affine_polynomial_cofinite _ _ t' nt' ep).and
      (trace_polynomial_formula A (MvPolynomial.map ρ P))).exists
    apply hx'.2
    rw [← ex,z,map_zero]
    rfl
  have hu := isUnit_iff_ne_zero.mpr nr
  let j : Z →+* E.toAffine.FunctionField := IsLocalization.Away.lift r hu
  have ej (x : U) : j (algebraMap U Z x) = F x := IsLocalization.Away.lift_eq r hu x
  exact ⟨j,fun b => (ej _).trans (hF b),fun b => (ej _).trans (congrFun fs b),fun b => (ej _).trans (fy b)⟩
#print axioms transport_vertical_refine
end Q484.Crystal
