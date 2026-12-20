import Q484.CrystalFull.TransportAvoidKernelGluePoint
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

include hp in
theorem transport_vertical_action_of_embedding (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (β : AddMonoid.End D.toAffine.Point) (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (surj : Function.Surjective red) (ar : affineReduction ι ρ E.toAffine D.toAffine red)
    (compat : ∀ z, red (a z) = β (red z))
    (W : WeierstrassCurve O) (ge : W.map ι = E) (gd : W.map ρ = D)
    {L : Type*} [CommRing L] [Algebra O L] (F : L →ₐ[O] E.toAffine.FunctionField)
    (inj : Function.Injective F)
    (fc : ∀ i, F (algebraMap O L i) = algebraMap K E.toAffine.FunctionField (ι i))
    (c : O) (X Y U V : L) (hx : F X = traceGenericX E.toAffine)
    (hy : F Y = traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField (ι c))
    (hu : F U = p (traceGenericX E.toAffine))
    (hv : F V = p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c)) :
    ∀ᶠ P in cofinite, ∀ h : L →+* k, (∀ i, h (algebraMap O L i) = ρ i) →
      h X = affineCoords D.toAffine P false → h Y = affineCoords D.toAffine P true - ρ c →
      h U = affineCoords D.toAffine (β P) false ∧ h V = affineCoords D.toAffine (β P) true - ρ c := by
  unfold represents at gb
  filter_upwards [gb] with P hP
  intro h hconst hX hY
  let e := AlgEquiv.ofInjective F inj
  let w : F.range →+* k := h.comp e.symm.toRingEquiv.toRingHom
  have H (z : L) : TransportAt w (F z) (h z) := by
    have eq : w (e z) = h z := congrArg h (e.symm_apply_apply z)
    rw [← eq]
    exact TransportAt.of_mem w (e z)
  have const (i : O) : TransportAt w (algebraMap K E.toAffine.FunctionField (ι i)) (ρ i) := by
    rw [← fc,← hconst]
    exact H _
  have xx := H X
  have yy := (H Y).add (const c)
  rw [hx,hX] at xx
  rw [hy,hY,sub_add_cancel,sub_add_cancel] at yy
  have coord (b : Bool) : TransportAt w (traceFormulaCoords E.toAffine b)
      (affineCoords D.toAffine P b) := by
    cases b
    · exact xx
    · exact yy
  have h₁ : TransportAt w (algebraMap K E.toAffine.FunctionField E.a₁) D.a₁ := by
    rw [show E.a₁ = ι W.a₁ from congrArg WeierstrassCurve.a₁ ge.symm,
      show D.a₁ = ρ W.a₁ from congrArg WeierstrassCurve.a₁ gd.symm]
    exact const _
  have h₂ : TransportAt w (algebraMap K E.toAffine.FunctionField E.a₂) D.a₂ := by
    rw [show E.a₂ = ι W.a₂ from congrArg WeierstrassCurve.a₂ ge.symm,
      show D.a₂ = ρ W.a₂ from congrArg WeierstrassCurve.a₂ gd.symm]
    exact const _
  have h₃ : TransportAt w (algebraMap K E.toAffine.FunctionField E.a₃) D.a₃ := by
    rw [show E.a₃ = ι W.a₃ from congrArg WeierstrassCurve.a₃ ge.symm,
      show D.a₃ = ρ W.a₃ from congrArg WeierstrassCurve.a₃ gd.symm]
    exact const _

  have res := (transport_vertical_affine_result ι ρ const A a p hp T g β gb red surj ar compat
    P hP.1 coord h₁ h₂ h₃ c).1 hP.2.2.1
  have uu := H U
  have vv := H V
  rw [hu] at uu
  rw [hv] at vv
  exact ⟨uu.unique (res false),vv.unique ((res true).sub (const c))⟩

#print axioms transport_vertical_action_of_embedding
end Q484.Crystal
