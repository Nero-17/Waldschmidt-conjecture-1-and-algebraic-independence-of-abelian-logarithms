import Q484.CrystalFull.TransportAtOrigin
import Q484.CrystalFull.TransportAvoidKernelResult
import Q484.CrystalFull.TransportAvoidKernelTranslate
import Q484.CrystalFull.LiftIntegral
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

include hc hp in
theorem transport_vertical_origin_result (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (β : AddMonoid.End D.toAffine.Point) (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (surj : Function.Surjective red) (ar : ∀ z, red z ≠ 0 → ∀ b, TransportAt v
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine z b))
      (affineCoords D.toAffine (red z) b))
    (compat : ∀ z, red (a z) = β (red z))
    (c : O)
    (hx : TransportAt v (traceGenericX E.toAffine /
      (traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField (ι c))) 0)
    (hy : TransportAt v (traceGenericY E.toAffine -
      algebraMap K E.toAffine.FunctionField (ι c))⁻¹ 0)
    (h₁ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₁) D.a₁)
    (h₂ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₂) D.a₂)
    (h₃ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₃) D.a₃)
    (h₄ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₄) D.a₄)
    (h₆ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₆) D.a₆) :
    TransportAt v (p (traceGenericX E.toAffine) /
      (p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c))) 0 ∧
      TransportAt v (p (traceGenericY E.toAffine) -
        algebraMap K E.toAffine.FunctionField (ι c))⁻¹ 0 := by
  letI := infinite_affine_points D.toAffine
  letI := finite_kernel_of_graph gb
  obtain ⟨q,hg,hb,hn,_⟩ := (gb.and ((trace_kernel_cofinite β).eventually
    (transport_vertical_distinct D))).exists
  have hq := hg.1
  obtain ⟨Q,e⟩ := surj q
  have eu : red (-a Q) = -β q := by rw [map_neg,compat,e]
  have aux (z : E.toAffine.Point) (u : D.toAffine.Point) (ez : red z = u) (hu : u ≠ 0) :
      z ≠ 0 ∧ ∀ b, TransportAt v (algebraMap K E.toAffine.FunctionField
        (affineCoords E.toAffine z b)) (affineCoords D.toAffine u b) := by
    subst u
    exact ⟨fun hz => hu (by rw [hz,map_zero]),ar z hu⟩
  obtain ⟨hQ,H⟩ := aux Q q e hq
  obtain ⟨hU,G⟩ := aux _ _ eu (neg_ne_zero.mpr hb)
  have chord : chordEquations (E.map (algebraMap K E.toAffine.FunctionField))
      (traceGenericX E.toAffine) (traceGenericY E.toAffine)
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine Q false))
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine Q true))
      (A.τ Q (traceGenericX E.toAffine)) (A.τ Q (traceGenericY E.toAffine)) := by
    cases Q with
    | zero => exact (hQ rfl).elim
    | some x y u => exact trace_atlas_chord A x y u
  obtain ⟨u,w,ou,ow,eq,_⟩ := Q484.Signed.sigma_laurent_long E.toAffine
  obtain ⟨f,fu,fw⟩ := trace_generic_embedding E.toAffine u w
    (trace_transcendental (AlgHom.id K (LaurentSeries K)) u ou) eq
  have he : (E.map (algebraMap K E.toAffine.FunctionField)).toAffine.Equation
      (traceGenericX E.toAffine) (traceGenericY E.toAffine) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply (show Function.Injective f from f.injective)
    simp only [map_add,map_mul,map_pow,fu,fw,WeierstrassCurve.map,AlgHom.commutes]
    exact eq
  have nz : traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField (ι c) ≠ 0 := by
    intro e
    rw [← fw,sub_eq_zero.mp e,AlgHom.commutes] at ow
    rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply] at ow
    by_cases hzero : ι c = 0
    · simp [hzero] at ow
    · rw [HahnSeries.order_single_of_ne hzero] at ow
      norm_num at ow
  have W := TransportAt.origin (W := E.map (algebraMap K E.toAffine.FunctionField))
    (E := D) (hc c) h₁ h₂ h₃ h₄ h₆ hx hy (H false) (H true) he nz chord
  refine (transport_vertical_result ι ρ hc A a p hp T g Q q (β q) (-β q) 0
    hU (neg_ne_zero.mpr hb) (add_neg_cancel _) hg ?_ G h₁ h₂ h₃
      (fun e => (e rfl).elim) (fun _ => hn) c).2 rfl
  intro b
  cases b
  · exact W.1
  · exact W.2
#print axioms transport_vertical_origin_result
end Q484.Crystal
