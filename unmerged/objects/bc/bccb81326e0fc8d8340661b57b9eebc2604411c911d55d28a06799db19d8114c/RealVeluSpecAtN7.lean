import Q484.Crystal.RealVeluSpecialN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluSpecAtN7 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    [DecidableEq U.toAffine.FunctionField]
    
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (j : Fin 4) [DecidableEq (spec z).toAffine.FunctionField]
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (law : TraceGenericFiber k) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ) j
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    let φ := β.comp src.toAddMonoidHom
    ∃ A : TraceAtlas (spec z).toAffine, ∃ pull : U.toAffine.FunctionField →ₐ[k] (spec z).toAffine.FunctionField,
      tracePullEval A φ pull ∧
      (letI := pull.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField (spec z).toAffine.FunctionField = firstDenominator j ^ 2) ∧
    ∃ _ : Finite φ.ker, ∃ _ : Fintype φ.ker, ∃ inst : Fintype (Multiplicative φ.ker),
    letI := inst
    Nat.card φ.ker = firstDenominator j ^ 2 ∧
    ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : (spec z).toAffine.Point, φ P ≠ 0 →
      (∑ i : Multiplicative φ.ker, affineCoords (spec z).toAffine (P + (i.toAdd : (spec z).toAffine.Point)) false) =
        a * affineCoords U.toAffine (φ P) false + b ∧
      (∑ i : Multiplicative φ.ker, affineCoords (spec z).toAffine (P + (i.toAdd : (spec z).toAffine.Point)) true) =
        c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  classical
  intro ζ J β src φ
  obtain ⟨A⟩ := trace_atlas (spec z).toAffine
  obtain ⟨C⟩ := trace_atlas U.toAffine
  exact ⟨A, firstDeuringRealVeluSpecialN7 (spec z) U A C hu a ha spec ss z rfl j count mul law⟩

#print axioms firstDeuringRealVeluSpecAtN7
end Q484.Crystal.NeroFirstCopy
