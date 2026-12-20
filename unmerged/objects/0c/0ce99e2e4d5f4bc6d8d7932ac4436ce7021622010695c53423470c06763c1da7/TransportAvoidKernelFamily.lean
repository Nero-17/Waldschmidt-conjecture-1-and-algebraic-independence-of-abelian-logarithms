import Q484.CrystalFull.TransportAvoidKernelBase
import Q484.CrystalFull.TransportLiftSquareOpens
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing
universe u
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
local notation "O" => traceTransportBall K
local notation "L" => ResidueField (traceTransportBall K)
set_option maxHeartbeats 3500000

theorem transport_vertical_family [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {ι : Type*} [Finite ι] (W : WeierstrassCurve O) (p : O)
    (hp : 0 < ‖(p : K)‖) (hlt : ‖(p : K)‖ < 1)
    (E : WeierstrassCurve L) [E.IsElliptic] (red : W.map (residue O) = E)
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : ι → AddMonoid.End E.toAffine.Point) (T : ι → Bool × Bool → MvPolynomial Bool L)
    (g : ∀ i, represents E (T i) (β i)) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    ∃ (c : O) (z : L), residue O c = z ∧
      (transportVertical c • W).map (traceTransportBall K).subtype =
        transportVertical (c : K) • W.map (traceTransportBall K).subtype ∧
      (∀ n : ℕ, let J := (Ideal.span {p})^(n+1)
        let q := Ideal.Quotient.mk J
        ∃ f : (O ⧸ J) →+* L,
        Function.Surjective f ∧ (∀ x, f x = 0 → IsNilpotent x) ∧
        f.comp q = residue O ∧ f (q c) = z ∧
        (transportVertical (q c) • W.map q).map f = transportVertical z • E) ∧
      ∀ i, (∀ P, P ≠ 0 → β i P = 0 →
      affineCoords E.toAffine P true - z ≠ 0 ∧ affineCoords E.toAffine (-P) true - z ≠ 0) ∧
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField) (d e t : R) (n : ℕ),
      let S := Algebra.adjoin L ({X/(t:E.toAffine.FunctionField),(t:E.toAffine.FunctionField)⁻¹} :
        Set E.toAffine.FunctionField)
      let b := (e:E.toAffine.FunctionField)^3/(t:E.toAffine.FunctionField)^n
      let U := transportOpen R (d:E.toAffine.FunctionField)
      let V := transportOpen S b
      tracePullEval A (β i) pull ∧ (t:E.toAffine.FunctionField) =
        Y - algebraMap L E.toAffine.FunctionField z ∧ d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
        b ∈ S ∧ (A.F 0 b).coeff 0 ≠ 0 ∧

      R ≤ U ∧ S ≤ V ∧ R ≤ U.comap pull ∧ S ≤ V.comap pull ∧
      R ⊔ V = transportOpen R (t.val*e.val) ∧
      R ⊔ S = transportOpen S t.val⁻¹ ∧
      (∀ hb : b ∈ S, IsCoprime (⟨t.val⁻¹,Algebra.subset_adjoin (by simp)⟩ : S) (⟨b,hb⟩ : S)) ∧
      Nonempty (transportSubH1 R S ≃ₗ[L] transportSubH1 U V) := by
  intro X Y R
  obtain ⟨z,h⟩ := transport_lift_opens E A β T g
  obtain ⟨c,hc,base,levels⟩ := transport_vertical_ball W p hp hlt z
  rw [red] at levels
  exact ⟨c,z,hc,base,levels,h⟩
#print axioms transport_vertical_family
end Q484.Crystal
