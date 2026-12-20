import Q484.CrystalFull.TransportAvoidKernelMarkedPull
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
theorem transport_vertical_chart_of_embedding (T : Bool × Bool → MvPolynomial Bool O)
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
    TraceChartAction ρ
      (fun b => if b then Y + algebraMap O L c else X)
      (fun b => if b then V + algebraMap O L c else U) D D β := by
  intro P hP h hconst source
  have hX : h X = affineCoords D.toAffine P false := congrFun source false
  have hY : h Y + ρ c = affineCoords D.toAffine P true := by
    have eq : h (Y + algebraMap O L c) = affineCoords D.toAffine P true := congrFun source true
    rwa [map_add,hconst] at eq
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
  rw [hy,hY,sub_add_cancel] at yy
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

  have res := transport_vertical_affine_result ι ρ const A a p hp T g β gb red surj ar compat
    P hP coord h₁ h₂ h₃
  have uu := H U
  have vv := (H V).add (const c)
  rw [hu] at uu
  rw [hv,sub_add_cancel] at vv
  have nz : β P ≠ 0 := by
    intro hz
    have aux (d : O) : p (traceGenericY E.toAffine) = algebraMap K E.toAffine.FunctionField (ι d) := by
      by_contra ne
      have hi := (res d).2 hz
      have u := (vv.sub (const d)).mul hi.2
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr ne),mul_zero] at u
      have h1 : TransportAt w 1 1 := by simpa using TransportAt.of_mem w 1
      exact zero_ne_one (u.unique h1)
    have bad := (aux 0).symm.trans (aux 1)
    simp at bad
  have values := (res c).1 nz
  refine ⟨nz,funext ?_⟩
  intro b
  cases b
  · exact uu.unique (values false)
  · change h (V + algebraMap O L c) = _
    rw [map_add,hconst]
    exact vv.unique (values true)

#print axioms transport_vertical_chart_of_embedding
end Q484.Crystal
