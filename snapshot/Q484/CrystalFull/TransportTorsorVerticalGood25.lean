import Q484.CrystalFull.TransportTorsorVerticalChoice25
import Q484.CrystalFull.TransportAvoidKernelRational
namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine Q484.CrystalFull
set_option maxHeartbeats 1800000

theorem transport_torsor_vertical_good25 {O k : Type*} [CommRing O] [Field k]
    [DecidableEq k] [Infinite k] [IsAlgClosed k]
    {D U : WeierstrassCurve k} [D.IsElliptic] [U.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (ρ : O →+* k) (A : TraceAtlas D.toAffine)
    (β : D.toAffine.Point →+ U.toAffine.Point) [Finite β.ker]
    (p : U.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (hp : tracePullEval A β p) (num den : Bool → MvPolynomial Bool O)
    (nz : ∀ b, aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ (den b)) ≠ 0)
    (form : ∀ b, p (traceFormulaCoords U.toAffine b) =
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ (num b)) /
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ (den b))) :
    ∀ᶠ q in cofinite, ((∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)) ≠ 0) ∧
      ∀ b, affineCoords U.toAffine (β q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (num b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b))) ∧ q ≠ 0 ∧ β q ≠ 0 := by
  have aux (b : Bool) : ∀ᶠ q in cofinite,
      eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)) ≠ 0 ∧
      affineCoords U.toAffine (β q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (num b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)) := by
    let y := aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ (den b))
    have h := map_mul (trace_function_germ A.F A.regular) y y⁻¹
    rw [mul_inv_cancel₀ (show y ≠ 0 from nz b),map_one] at h
    change ((fun _ : D.toAffine.Point => (1 : k)) : Germ cofinite k) =
      ((fun q => (A.F q y).coeff 0) : Germ (cofinite : Filter D.toAffine.Point) k) *
      ((fun q => (A.F q y⁻¹).coeff 0) : Germ (cofinite : Filter D.toAffine.Point) k) at h
    rw [← Germ.coe_mul] at h
    unfold tracePullEval at hp
    filter_upwards [Germ.coe_eq.mp h,hp,trace_polynomial_formula A (MvPolynomial.map ρ (den b)),
      trace_rational_formula A (MvPolynomial.map ρ (num b)) (MvPolynomial.map ρ (den b))] with q hq ev poly rat
    change (1 : k) = (A.F q y).coeff 0 * (A.F q y⁻¹).coeff 0 at hq
    have ne : eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)) ≠ 0 := by
      rw [← poly]
      intro e
      change (A.F q y).coeff 0 = 0 at e
      rw [e,zero_mul] at hq
      exact one_ne_zero hq
    refine ⟨ne,?_⟩
    have eq : (A.F q (p (traceFormulaCoords U.toAffine b))).coeff 0 =
        affineCoords U.toAffine (β q) b := by
      cases b
      · exact ev.1
      · exact ev.2
    rw [form b] at eq
    exact eq.symm.trans (rat ne)
  filter_upwards [aux false,aux true,(Set.finite_singleton (0 : D.toAffine.Point)).eventually_cofinite_notMem,
    (trace_kernel_cofinite β).eventually (Set.finite_singleton (0 : U.toAffine.Point)).eventually_cofinite_notMem]
    with q h₀ h₁ hq hb
  exact ⟨⟨fun b => by cases b; exact h₀.1; exact h₁.1,
    fun b => by cases b; exact h₀.2; exact h₁.2⟩,hq,hb⟩
#print axioms transport_torsor_vertical_good25
end Q484.Crystal
