import Q484.CrystalFull.TransportIntegralRankLift
import Q484.CrystalFull.TransportIntegralGlueInfinity
import Q484.CrystalFull.LiftValuation

namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 6000
variable {K F : Type*} [NormedField K] [IsUltrametricDist K] [Field F]
    [DecidableEq F] [IsAlgClosed F] [Infinite F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    [IsLocalHom α] (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    {E : WeierstrassCurve F} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve (ResidueField O)} [D.IsElliptic]
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O F) = E) (gd : W.map (residue O) = D)
    (A : TraceAtlas E.toAffine) (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (hp : tracePullEval A a p)
    (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map (algebraMap O F) ∘ T) a)
    (gb : represents D (MvPolynomial.map (residue O) ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point) (surj : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (compat : ∀ z, red (a z) = β (red z)) (c : O)
local notation "M" => E.toAffine.FunctionField

include hvα ge gd hp g gb surj spec compat in
theorem transport_integral_glue_lift
    (avoidF : ∀ P, P ≠ 0 → a P = 0 → affineCoords E.toAffine P true - (c:F) ≠ 0)
    (avoid : ∀ P, P ≠ 0 → β P = 0 → affineCoords D.toAffine P true - residue O c ≠ 0) :
    letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap F M (c:F)
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let t : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    ∃ (d e : R) (v : S), d+t*e = 1 ∧ d.val*p x ∈ R ∧ d.val*p y ∈ R ∧
      e.val*(p x/p y) ∈ R ∧ e.val*(p y)⁻¹ ∈ R ∧
      (1+v.val*y⁻¹)*(p x/p y) ∈ S ∧ (1+v.val*y⁻¹)*(p y)⁻¹ ∈ S := by
  letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
  haveI : IsAlgClosed (ResidueField O) := trace_residue_closed O
  have tower : ∀ b : O, algebraMap O M b = algebraMap F M (algebraMap O F b) := fun _ => rfl
  have ar := affine_reduction_of_residue (R:=↥O) _ _ E D red spec
  have rank := transport_integral_rank_lift O ι α hvα
  obtain ⟨d,e,h,dx,dy,eu,ew⟩ := transport_integral_glue_affine tower (residue O)
    residue_surjective rank A a p hp T g β gb red surj ar compat W ge gd c avoidF avoid
  obtain ⟨v,vu,vw⟩ := transport_integral_glue_infinity tower (residue O)
    residue_surjective rank A a p hp T g β gb red surj ar compat W ge gd c
  exact ⟨d,e,v,Subtype.ext h,dx,dy,eu,ew,vu,vw⟩

#print axioms transport_integral_glue_lift
end Q484.Crystal
