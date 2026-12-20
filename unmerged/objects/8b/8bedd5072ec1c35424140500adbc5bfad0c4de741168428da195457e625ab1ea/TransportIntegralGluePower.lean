import Q484.CrystalFull.TransportIntegralGlueLift
import Q484.CrystalFull.TransportAvoidKernelMarked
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
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (surj : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ z, red ((a^n) z) = (β^n) (red z))
    (n : ℕ) (A : TraceAtlas E.toAffine)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (hp : tracePullEval A (a^n) p)
    (c : O)
local notation "M" => E.toAffine.FunctionField

include hvα ge gd hp g rat ne surj spec comm in
theorem transport_integral_glue_power
    (avoidF : ∀ P, P ≠ 0 → (a^n) P = 0 → affineCoords E.toAffine P true - (c:F) ≠ 0)
    (avoid : ∀ P, P ≠ 0 → (β^n) P = 0 → affineCoords D.toAffine P true - residue O c ≠ 0) :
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
  obtain ⟨U,hU,hV⟩ := (transport_vertical_marked O E D a β T g rat ne red surj spec comm).2 n
  exact transport_integral_glue_lift O ι α hvα W ge gd A (a^n) p hp (β^n) U hU hV
    red surj spec (comm n) c avoidF avoid
#print axioms transport_integral_glue_power
end Q484.Crystal
