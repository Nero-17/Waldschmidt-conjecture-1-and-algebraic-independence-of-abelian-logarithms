import Q484.CrystalFull.TransportAvoidKernelGeometric
import Q484.CrystalFull.TransportAvoidKernelRational
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial Filter
set_option maxHeartbeats 1800000
variable {O k K : Type*} [CommRing O] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve k} [D.IsElliptic]
    [Algebra O E.toAffine.FunctionField]
    {R : Subalgebra O E.toAffine.FunctionField}
    [DecidableEq k] [IsAlgClosed k] [Infinite k] [DecidableEq D.toAffine.FunctionField]

theorem transport_open_cross_pull (ι : O →+* K) (ρ : O →+* k)
    (v : R →+* D.toAffine.FunctionField)
    (hc : ∀ c : O, TransportAt v (algebraMap K E.toAffine.FunctionField (ι c))
      (algebraMap k D.toAffine.FunctionField (ρ c)))
    (A : TraceAtlas E.toAffine) (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A a p)
    (B : TraceAtlas D.toAffine) (β : AddMonoid.End D.toAffine.Point)
    (q : D.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (hq : tracePullEval B β q)
    (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (h : ∀ b, TransportAt v (traceFormulaCoords E.toAffine b) (traceFormulaCoords D.toAffine b))
    (b : Bool) :
    TransportAt v (p (traceFormulaCoords E.toAffine b)) (q (traceFormulaCoords D.toAffine b)) := by
  have H (f : MvPolynomial Bool O) : TransportAt v
      (aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ι f))
      (aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ f)) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.map_C,aeval_C]
      exact hc c
    | add f g hf hg =>
      simp only [map_add]
      exact hf.add hg
    | mul_X f i hf =>
      simp only [map_mul,MvPolynomial.map_X,aeval_X]
      exact hf.mul (h i)
  rw [transport_vertical_pull_formula A a p hp _ g b,transport_vertical_pull_formula B β q hq _ gb b]
  refine (H _).div (H _) ?_
  letI : Infinite D.toAffine.Point := infinite_affine_points _
  unfold represents at gb
  obtain ⟨P,hP,he⟩ := (gb.and (trace_polynomial_formula B (MvPolynomial.map ρ (T (true,b))))).exists
  intro hz
  apply hP.2.1 b
  change eval (affineCoords D.toAffine P) (MvPolynomial.map ρ (T (true,b))) = 0
  simp only [Function.comp_apply] at hz
  rw [← he,hz,map_zero]
  rfl

theorem transport_open_cross {O₁ M₁ O₂ M₂ S L : Type*}
    [CommRing O₁] [Field M₁] [Algebra O₁ M₁] [CommRing O₂] [Field M₂] [Algebra O₂ M₂]
    [CommRing S] [Field L] {R₁ : Subalgebra O₁ M₁} {R₂ : Subalgebra O₂ M₂}
    (j : S →+* L) (hj : Function.Injective j) (f : R₁ →+* S) (g : R₂ →+* S)
    {y : M₁} {z : M₂} {Y : L} (hy : y ≠ 0)
    (h : TransportAt (j.comp f) y Y) (k : TransportAt (j.comp g) z Y)
    (e : R₁) (d : R₂) (hew : e.val*y⁻¹ ∈ R₁) (hdy : d.val*z ∈ R₂) :
    f ⟨_,hew⟩ * g ⟨_,hdy⟩ = f e * g d := by
  have H := (TransportAt.of_mem (j.comp f) ⟨_,hew⟩).mul h
  change TransportAt (j.comp f) (e.val*y⁻¹*y) _ at H
  rw [mul_assoc,inv_mul_cancel₀ hy,mul_one] at H
  have he : j (f ⟨_,hew⟩) * Y = j (f e) := H.unique (TransportAt.of_mem _ e)
  have hd : j (g ⟨_,hdy⟩) = j (g d) * Y :=
    (TransportAt.of_mem (j.comp g) ⟨_,hdy⟩).unique ((TransportAt.of_mem _ d).mul k)
  apply hj
  rw [map_mul,map_mul,hd,mul_comm (j (g d)),← mul_assoc,he]
#print axioms transport_open_cross
#print axioms transport_open_cross_pull
end Q484.Crystal


