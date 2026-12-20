import Q484.CrystalFull.TransportAvoidKernelGeometric
import Q484.CrystalFull.TransportAvoidKernelAffineResult
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial Filter WeierstrassCurve.Affine
variable {O k K : Type*} [CommRing O] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve k} [D.IsElliptic]
    [Algebra O E.toAffine.FunctionField]
    {R : Subalgebra O E.toAffine.FunctionField} {v : R →+* k}
    (ι : O →+* K) (ρ : O →+* k)
    (hc : ∀ c : O, TransportAt v (algebraMap K E.toAffine.FunctionField (ι c)) (ρ c))
    (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A a p)
set_option maxHeartbeats 1400000

variable [DecidableEq k] [IsAlgClosed k] [Infinite k]

theorem transport_vertical_generic_constant [IsDomain O] [Algebra O K] [IsFractionRing O K]
    {w : R →+* K} (h : ∀ i : O, TransportAt w
      (algebraMap K E.toAffine.FunctionField (algebraMap O K i)) (algebraMap O K i))
    (z : K) : TransportAt w (algebraMap K E.toAffine.FunctionField z) z := by
  obtain ⟨m,d,hd,e⟩ := IsFractionRing.div_surjective O z
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr
    (nonZeroDivisors.ne_zero hd)
  rw [← e,map_div₀]
  exact (h m).div (h d) hn

include hc hp in
theorem transport_vertical_glue_point (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (β : AddMonoid.End D.toAffine.Point) (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (surj : Function.Surjective red) (ar : ∀ z, red z ≠ 0 → ∀ b, TransportAt v
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine z b))
      (affineCoords D.toAffine (red z) b))
    (compat : ∀ z, red (a z) = β (red z))

    (W : WeierstrassCurve O) (ge : W.map ι = E) (gd : W.map ρ = D)
    (X Y : R) (hx : X.val = traceGenericX E.toAffine) (hy : Y.val = traceGenericY E.toAffine)
    (c : O) (t : R) (ht : t.val = traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField (ι c))
    (avoid : ∀ P, P ≠ 0 → β P = 0 → affineCoords D.toAffine P true - ρ c ≠ 0) :
    (∃ d : R, v d ≠ 0 ∧ d.val*p (traceGenericX E.toAffine) ∈ R ∧
      d.val*(p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c)) ∈ R) ∨
    (v t ≠ 0 ∧ ∃ e : R, v e ≠ 0 ∧ e.val*(p (traceGenericX E.toAffine) /
      (p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c))) ∈ R ∧
      e.val*(p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c))⁻¹ ∈ R) := by
  obtain ⟨P,hP,px,py⟩ := transport_vertical_geometric ι ρ hc W ge gd X Y hx hy
  have H := TransportAt.of_mem v X
  have G := TransportAt.of_mem v Y
  rw [hx,← px] at H
  rw [hy,← py] at G
  have h (b : Bool) : TransportAt v (traceFormulaCoords E.toAffine b) (affineCoords D.toAffine P b) := by
    cases b
    · exact H
    · exact G
  have h₁ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₁) D.a₁ := by
    rw [show E.a₁ = ι W.a₁ from congrArg WeierstrassCurve.a₁ ge.symm,
      show D.a₁ = ρ W.a₁ from congrArg WeierstrassCurve.a₁ gd.symm]
    exact hc _
  have h₂ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₂) D.a₂ := by
    rw [show E.a₂ = ι W.a₂ from congrArg WeierstrassCurve.a₂ ge.symm,
      show D.a₂ = ρ W.a₂ from congrArg WeierstrassCurve.a₂ gd.symm]
    exact hc _
  have h₃ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₃) D.a₃ := by
    rw [show E.a₃ = ι W.a₃ from congrArg WeierstrassCurve.a₃ ge.symm,
      show D.a₃ = ρ W.a₃ from congrArg WeierstrassCurve.a₃ gd.symm]
    exact hc _
  have res := transport_vertical_affine_at ι ρ hc A a p hp T g β gb red surj ar compat
    P hP h h₁ h₂ h₃ c
  by_cases hz : β P = 0
  · have u := TransportAt.of_mem v t
    rw [ht] at u
    exact Or.inr ⟨(u.unique (G.sub (hc c))).trans_ne (avoid P hP hz),
      (res.2 hz).1.pair (res.2 hz).2⟩
  · exact Or.inl ((res.1 hz false).pair ((res.1 hz true).sub (hc c)))
#print axioms transport_vertical_glue_point
end Q484.Crystal
