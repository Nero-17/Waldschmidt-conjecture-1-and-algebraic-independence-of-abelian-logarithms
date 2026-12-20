import Q484.Curve.TraceScalarStrict
import Q484.Curve.NormalizedCounterexample

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

variable [DecidableEq Ω] (A : AbelianVariety ℚ)
    (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints)
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
        (e (σ • x)).val (absoluteFive σ j))
    (hr : Module.finrank ℤ A.points = 2)

include split hr in
theorem traceUniformCMWitness :
    ∃ z : A.pointsOver Ω, z ∉ divisionSet (A.extend Ω).range ∧
      ∀ (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
        [NormedAlgebra ℚ_[p] k] (emb : Ω →+* k) (L : GeoPoints →+ k),
        (∀ x, ParameterLimit (K := k) p (emb ∘ ellipticParameter) x (L x)) →
        z ∈ logPreimage (A.extend Ω).range (traceLogWitness e L) k := by
  let u := e.toAddMonoidHom.comp (A.extend Ω)
  have hi : Function.Injective u := e.injective.comp (A.extend_injective Ω)
  have hrange : Module.finrank ℤ u.range = 2 :=
    (LinearEquiv.ofInjective u.toIntLinearMap hi).finrank_eq.symm.trans hr
  obtain ⟨T,hT,hinf⟩ := rankTwoInfinite u.range hrange
  have he : (A.extend Ω).range.map e.toAddMonoidHom = u.range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y,rfl⟩,rfl⟩
  let I := ellipticCM algebraicI algebraicI_sq
  let c := ellipticConj algebraicConj
  let perm := (absoluteFive algebraicConjAlg).symm
  have fixed : ∀ x ∈ u.range, traceAction c perm x = x := by
    intro x hx
    apply Subtype.ext
    funext j
    obtain ⟨y,rfl⟩ := hx
    change ellipticConj algebraicConj ((u y).val (perm j)) = (u y).val j
    have hc (z : GeoPoints) : ellipticConj algebraicConj z =
        descentPointMap algebraicConjAlg.toRingEquiv.toRingHom z := by cases z <;> rfl
    rw [hc]
    have hs := split algebraicConjAlg (A.extend Ω y) ((absoluteFive algebraicConjAlg).symm j)
    rw [Equiv.apply_symm_apply,show algebraicConjAlg • A.extend Ω y = A.extend Ω y from
      smul_extendPoints algebraicConjAlg y] at hs
    exact hs
  refine ⟨e.symm (traceAction I 1 T), ?_, ?_⟩
  · rw [scheme_division_iff e _ _ he, e.apply_symm_apply]
    have rev := trace_CM_reverse I c perm
      (ellipticCM_reverse algebraicI algebraicI_sq algebraicConj algebraicConj_I) T
    rw [fixed T hT] at rev
    exact cm_not_divisible _ _ _ T fixed rev
      (trace_CM_square I (ellipticCM_square algebraicI algebraicI_sq) T) hinf
  · intro p _ k _ _ _ emb L hn
    apply (scheme_log_iff e _ _ he (traceLogWitness e L) (traceLog L)
      (LinearEquiv.refl k _) (fun _ => rfl) _).mpr
    rw [e.apply_symm_apply]
    have eq : traceLog L (traceAction I 1 T) = emb algebraicI • traceLog L T := by
      funext j
      exact elliptic_log_cm p emb algebraicI algebraicI_sq L hn (T.val j.succ)
    change traceLog L (traceAction I 1 T) ∈ Submodule.span k (traceLog L '' (u.range : Set _))
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T,hT,rfl⟩)

#print axioms traceUniformCMWitness
end
end Q484.Curve

