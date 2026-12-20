import Q484.Crystal.RealVeluSpecSumN7
import Q484.Crystal.RealVeluDegreeAtN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluBothDegreeN7 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (j : Fin 4)
    [DecidableEq (spec z).toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (law : TraceGenericFiber k)
    {L : Type} [Field L] [CharZero L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    (generic : TraceGenericFiber L)
    (V W : WeierstrassCurve.Affine L) [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (atlas : TraceAtlas V) (ψ : V.Point →+ W.Point)
    (p : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval atlas ψ p)
    (r : V.Point →+ (spec z).toAffine.Point)
    (H : AddSubgroup V.Point) [Fintype H] (hk : ψ.ker = H)
    (good : ∃ e : killedBy 4900 V.Point ≃+ killedBy 4900 (spec z).toAffine.Point,
      ∀ x, (e x).val = r x.val) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ) j
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    let φ := β.comp src.toAddMonoidHom
    (∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0) →
    ∃ (A : TraceAtlas (spec z).toAffine) (C : TraceAtlas U.toAffine)
      (pull : U.toAffine.FunctionField →ₐ[k] (spec z).toAffine.FunctionField),
      tracePullEval A φ pull ∧
      (letI := pull.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField (spec z).toAffine.FunctionField =
         firstDenominator j ^ 2) ∧
    Finite φ.ker ∧ Nat.card φ.ker = firstDenominator j ^ 2 ∧
    Nat.card H = firstDenominator j ^ 2 ∧
    (letI := p.toRingHom.toAlgebra
     Module.finrank W.FunctionField V.FunctionField = firstDenominator j ^ 2) ∧
    ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : (spec z).toAffine.Point, φ P ≠ 0 →
      (∑ i : H, affineCoords (spec z).toAffine (P + r i.val) false) =
        a * affineCoords U.toAffine (φ P) false + b ∧
      (∑ i : H, affineCoords (spec z).toAffine (P + r i.val) true) =
        c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  intro ζ J β src φ hH
  obtain ⟨A,C,pull,check,degree,fin,ker,card,sums⟩ :=
    firstDeuringRealVeluSpecSumN7 U hu a ha spec ss z j count mul law r H good hH
  exact ⟨A,C,pull,check,degree,fin,ker,card,
    firstDeuringRealVeluDegreeAtN7 generic atlas ψ j H hk card p ev,sums⟩
#print axioms firstDeuringRealVeluBothDegreeN7
end Q484.Crystal.NeroFirstCopy
