import Q484.Crystal.RealVeluPullN7
import Q484.Crystal.RealVeluFiniteN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluSpecialN7 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (D U : WeierstrassCurve k) [D.IsElliptic] [U.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (A : TraceAtlas D.toAffine) (C : TraceAtlas U.toAffine)
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (same : D = spec z) (j : Fin 4)
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (law : TraceGenericFiber k) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ) j
    let src := (specialN7Identify same).trans (specialN7Pick spec U hu ss z)
    let φ := β.comp src.toAddMonoidHom
    ∃ pull : U.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField,
      tracePullEval A φ pull ∧
      (letI := pull.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField D.toAffine.FunctionField = firstDenominator j ^ 2) ∧
    ∃ _ : Finite φ.ker, ∃ _ : Fintype φ.ker, ∃ inst : Fintype (Multiplicative φ.ker),
    letI := inst
    Nat.card φ.ker = firstDenominator j ^ 2 ∧
    ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : D.toAffine.Point, φ P ≠ 0 →
      (∑ i : Multiplicative φ.ker, affineCoords D.toAffine (P + (i.toAdd : D.toAffine.Point)) false) =
        a * affineCoords U.toAffine (φ P) false + b ∧
      (∑ i : Multiplicative φ.ker, affineCoords D.toAffine (P + (i.toAdd : D.toAffine.Point)) true) =
        c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  classical
  intro ζ J β src φ
  obtain ⟨pull,ev,degree,fin,card⟩ :=
    firstDeuringRealVeluPullN7 D U A C hu a ha spec ss z same j count mul law
  letI : Finite φ.ker := fin
  letI : Fintype φ.ker := Fintype.ofFinite _
  letI : Fintype (Multiplicative φ.ker) := Fintype.ofFinite _
  refine ⟨pull,ev,degree,fin,inferInstance,inferInstance,card,?_⟩
  exact deuring72_velu_points A C φ pull ev (degree.trans card.symm)
#print axioms firstDeuringRealVeluSpecialN7
end Q484.Crystal.NeroFirstCopy
