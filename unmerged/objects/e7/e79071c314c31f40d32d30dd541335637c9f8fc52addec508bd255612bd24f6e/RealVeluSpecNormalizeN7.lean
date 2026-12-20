import Q484.Crystal.RealVeluSpecSumN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluSpecNormalizeN7 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (j : Fin 4)
    [DecidableEq (spec z).toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (law : TraceGenericFiber k)
    {G : Type} [AddCommGroup G] (r : G →+ (spec z).toAffine.Point)
    (H : AddSubgroup G) [Fintype H] [DecidableEq H]
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 (spec z).toAffine.Point,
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
    let correction := ∑ i ∈ Finset.univ.erase (0 : H),
      affineCoords (spec z).toAffine (r i.val) false
    ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : (spec z).toAffine.Point, φ P ≠ 0 →
      (∑ i : H, affineCoords (spec z).toAffine (P + r i.val) false) - correction =
        a * affineCoords U.toAffine (φ P) false + (b - correction) ∧
      (∑ i : H, affineCoords (spec z).toAffine (P + r i.val) true) =
        c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  intro ζ J β src φ hH
  obtain ⟨A,C,pull,ev,degree,fin,card,hcard,a₀,b₀,c₀,d₀,e₀,ha₀,hc₀,rel,pts⟩ :=
    firstDeuringRealVeluSpecSumN7 U hu a ha spec ss z j count mul law r H good hH
  refine ⟨A,C,pull,ev,degree,fin,card,hcard,?_⟩
  intro correction
  refine ⟨a₀,b₀,c₀,d₀,e₀,ha₀,hc₀,rel,?_⟩
  intro P hp
  exact ⟨(congrArg (fun x : k => x - correction) (pts P hp).1).trans
    (add_sub_assoc _ _ _), (pts P hp).2⟩
#print axioms firstDeuringRealVeluSpecNormalizeN7
end Q484.Crystal.NeroFirstCopy
