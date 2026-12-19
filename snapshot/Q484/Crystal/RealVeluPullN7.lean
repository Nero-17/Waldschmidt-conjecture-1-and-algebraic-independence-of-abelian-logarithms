import Q484.Crystal.ExceptionNeroFirstVeluCanonical
import Q484.Crystal.ExceptionNeroFirstVeluForward
import Q484.MixedSlots.FirstPeriodVeluPull

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluPullN7 {k : Type} [Field k] [DecidableEq k]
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
      Finite φ.ker ∧ Nat.card φ.ker = firstDenominator j ^ 2 := by
  classical
  intro ζ J β src φ
  obtain ⟨cycl,twist,jj,_⟩ := specialN7Canonical U hu a ha
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations ζ J cycl twist
  have order := firstPeriodLocalOrder J (firstPeriodPointW ζ) jj ww anti
    (count _ U 25 (by decide) (by decide)) (count _ U 196 (by decide) (by decide))
    (count _ U (25^2) (by decide) (by decide)) (count _ U (196^2) (by decide) (by decide))
  obtain ⟨rb,ra⟩ := firstPeriodBetaRational (V:=U.toAffine) ζ J
    (specialN7ZetaEnd U hu).property (specialN7JEnd U hu a ha).property j
  obtain ⟨rs,ri⟩ := firstSourceRat spec U hu ss z same
  letI : CharP D.toAffine.FunctionField 3 := trace_field_char 3 D.toAffine
  letI : CharP U.toAffine.FunctionField 3 := trace_field_char 3 U.toAffine
  obtain ⟨pull,ev,degree,fin⟩ := firstVeluForward D law A U C β src j (order j)
    (firstPeriodPointAdj J (firstPeriodPointW ζ) j)
    (firstPeriodBetaPair J (firstPeriodPointW ζ) jj ww anti j) rb ra rs ri mul
  let e : φ.ker ≃ β.ker :=
    { toFun := fun x => ⟨src x.val,x.property⟩
      invFun := fun x => ⟨src.symm x.val,by
        change β (src (src.symm x.val)) = 0
        rw [src.apply_symm_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (src.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (src.apply_symm_apply x.val) }
  have card : Nat.card φ.ker = firstDenominator j ^ 2 :=
    (Nat.card_congr e).trans (order j)
  exact ⟨pull,ev,degree.trans card,fin,card⟩

theorem firstDeuringRealVeluArrowPullN7 {L : Type} [Field L] [DecidableEq L]
    [Infinite L] [IsAlgClosed L] {V W : WeierstrassCurve.Affine L}
    [V.IsElliptic] [W.IsElliptic] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point)
    (H : AddSubgroup V.Point) [Fintype H] [DecidableEq H] (hk : φ.ker = H)
    (coords : ∀ P, P ∉ H →
      affineCoords W (φ P) false =
        (∑ h : H, affineCoords V (P+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:H), affineCoords V h.val false ∧
      affineCoords W (φ P) true = ∑ h : H, affineCoords V (P+h.val) true) :
    ∃ pull : W.FunctionField →ₐ[L] V.FunctionField, tracePullEval A φ pull ∧
      pull (traceGenericX W) = (∑ h : H, A.τ h.val (traceGenericX V)) -
        algebraMap L V.FunctionField (∑ h ∈ Finset.univ.erase (0:H), affineCoords V h.val false) ∧
      pull (traceGenericY W) = ∑ h : H, A.τ h.val (traceGenericY V) := by
  letI : Finite φ.ker := by rw [hk]; infer_instance
  apply firstPeriodVeluPull A B φ (fun h : H => h.val)
    (∑ h ∈ Finset.univ.erase (0:H), affineCoords V h.val false)
  exact fun P away => coords P (fun h => away ⟨⟨P,h⟩,rfl⟩)

theorem firstDeuringRealVeluSpecialPullN7 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (j : Fin 4)
    [DecidableEq (spec z).toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (law : TraceGenericFiber k) :
    let β := firstPeriodPointMaps (specialN7JEnd U hu a ha).val
      (firstPeriodPointW (specialN7ZetaEnd U hu).val) j
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans
      (specialN7Pick spec U hu ss z)
    let φ := β.comp src.toAddMonoidHom
    ∃ (A : TraceAtlas (spec z).toAffine)
      (pull : U.toAffine.FunctionField →ₐ[k] (spec z).toAffine.FunctionField),
      tracePullEval A φ pull ∧
      (letI := pull.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField (spec z).toAffine.FunctionField =
         firstDenominator j ^ 2) ∧
      Finite φ.ker ∧ Nat.card φ.ker = firstDenominator j ^ 2 := by
  classical
  intro β src φ
  obtain ⟨A⟩ := trace_atlas (spec z).toAffine
  obtain ⟨C⟩ := trace_atlas U.toAffine
  exact ⟨A,firstDeuringRealVeluPullN7 (spec z) U A C hu a ha spec ss z rfl j count mul law⟩

#print axioms firstDeuringRealVeluSpecialPullN7
#print axioms firstDeuringRealVeluPullN7
#print axioms firstDeuringRealVeluArrowPullN7
end Q484.Crystal.NeroFirstCopy
