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
theorem transport_vertical_affine_at (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (β : AddMonoid.End D.toAffine.Point) (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (surj : Function.Surjective red) (ar : ∀ z, red z ≠ 0 → ∀ b, TransportAt v
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine z b))
      (affineCoords D.toAffine (red z) b))
    (compat : ∀ z, red (a z) = β (red z))
    (P : D.toAffine.Point) (hP : P ≠ 0)
    (h : ∀ b, TransportAt v (traceFormulaCoords E.toAffine b) (affineCoords D.toAffine P b))
    (h₁ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₁) D.a₁)
    (h₂ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₂) D.a₂)
    (h₃ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₃) D.a₃)
    (c : O) :
    (β P ≠ 0 → ∀ b, TransportAt v (p (traceFormulaCoords E.toAffine b))
      (affineCoords D.toAffine (β P) b)) ∧
    (β P = 0 → TransportAt v (p (traceGenericX E.toAffine) /
      (p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c))) 0 ∧
      TransportAt v (p (traceGenericY E.toAffine) -
        algebraMap K E.toAffine.FunctionField (ι c))⁻¹ 0) := by
  obtain ⟨q,hq,hx,hg,hb,hn,hy⟩ := transport_vertical_translate D _ β gb P hP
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
  have eq := (affine_chord_iff D.toAffine P q (P+q) hP hq hg.1 hx).mp rfl
  have W := TransportAt.chord (W := E.map (algebraMap K E.toAffine.FunctionField))
    (E := D) h₁ h₂ h₃ (h false) (h true) (H false) (H true) chord eq hx
  refine transport_vertical_result ι ρ hc A a p hp T g Q (P+q) (β (P+q)) (-β q) (β P)
    hU (neg_ne_zero.mpr hb) (by rw [map_add,add_neg_cancel_right]) hg ?_ G h₁ h₂ h₃ hn hy c
  intro b
  cases b
  · exact W.1
  · exact W.2

include hc hp in
theorem transport_vertical_affine_result (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (β : AddMonoid.End D.toAffine.Point) (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (surj : Function.Surjective red) (ar : affineReduction ι ρ E.toAffine D.toAffine red)
    (compat : ∀ z, red (a z) = β (red z))
    (P : D.toAffine.Point) (hP : P ≠ 0)
    (h : ∀ b, TransportAt v (traceFormulaCoords E.toAffine b) (affineCoords D.toAffine P b))
    (h₁ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₁) D.a₁)
    (h₂ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₂) D.a₂)
    (h₃ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₃) D.a₃)
    (c : O) :
    (β P ≠ 0 → ∀ b, TransportAt v (p (traceFormulaCoords E.toAffine b))
      (affineCoords D.toAffine (β P) b)) ∧
    (β P = 0 → TransportAt v (p (traceGenericX E.toAffine) /
      (p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c))) 0 ∧
      TransportAt v (p (traceGenericY E.toAffine) -
        algebraMap K E.toAffine.FunctionField (ι c))⁻¹ 0) := by
  refine transport_vertical_affine_at ι ρ hc A a p hp T g β gb red surj ?_ compat P hP h h₁ h₂ h₃ c
  intro z hu b
  obtain ⟨f,ef,eg⟩ := ar.1 z hu
  rw [ef,eg]
  exact hc _
#print axioms transport_vertical_affine_result
end Q484.Crystal
