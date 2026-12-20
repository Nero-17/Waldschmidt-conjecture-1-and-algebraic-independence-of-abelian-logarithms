import Q484.Curve.TraceModelSimpleN7
import Q484.Curve.TraceBasisCp
import Q484.Curve.SigmaExponentialRankCp

namespace Q484.Curve
open Module Q484.Geometry Q484.Rank CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

private theorem strictTransportTraceN7 {X Y Z V K : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup V]
    [Field K] [CharZero K] [Module K V]
    (e : X ≃+ Y) (f : Z →+ X) (g : Z →+ Y) (L : Y →+ V)
    (comm : ∀ z, g z = e (f z))
    (strict : divisionSet f.range ⊂ logPreimage f.range (L.comp e.toAddMonoidHom) K) :
    divisionSet g.range ⊂ logPreimage g.range L K := by
  refine ⟨division_le_log _ _, fun h => strict.2 ?_⟩
  intro x hx
  have inc : (L.comp e.toAddMonoidHom) '' (f.range : Set X) ⊆ L '' (g.range : Set Y) := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, comm z⟩, rfl⟩
  have hy : e x ∈ logPreimage g.range L K := by
    change L (e x) ∈ Submodule.span K (L '' (g.range : Set Y))
    exact (Submodule.span_mono (R := K) inc) hx
  obtain ⟨b, hb, z, hz⟩ := h hy
  refine ⟨b, hb, z, e.injective ?_⟩
  rw [← comm, map_nsmul, hz]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem traceBasisStrictN7 (A : AbelianVariety ℚ)
    (b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
    (p : ℕ) [Fact p.Prime] (emb : Ω →+* PadicComplex p)
    (strict : divisionSet (A.extend Ω).range ⊂
      logPreimage (A.extend Ω).range (traceBasisCp A b p emb) (PadicComplex p)) :
    letI := emb.toAlgebra
    let Γ := (modelInclusion (powerBaseObject A) A (traceIsoN7 A)).range
    divisionSet Γ ⊂ logPreimage Γ ((powerBaseObject A).basisLog b p (PadicComplex p))
      (PadicComplex p) := by
  letI := emb.toAlgebra
  intro Γ
  refine strictTransportTraceN7 (K := PadicComplex p) (extendedPoints A) (A.extend Ω)
    (modelInclusion (powerBaseObject A) A (traceIsoN7 A))
    ((powerBaseObject A).basisLog b p (PadicComplex p)) ?_ strict
  intro z
  apply Additive.toMul.injective
  change ambientBasePoint ((A.extend Ω z).toMul) ≫ 𝟙 _ =
    ambientBasePoint ((A.extend Ω z).toMul)
  exact Category.comp_id _

#print axioms traceBasisStrictN7
end
end Q484.Curve



