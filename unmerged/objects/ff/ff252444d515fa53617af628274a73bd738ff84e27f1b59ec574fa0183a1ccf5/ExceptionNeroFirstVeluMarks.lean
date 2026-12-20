import Q484.Crystal.ExceptionNeroFirstVeluCanonical
import Q484.MixedSlots.FirstPeriodVeluConjugateMark
import Q484.MixedSlots.FirstPeriodIntegralFamily

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.CrystalFull Q484.Height IsLocalRing WeierstrassCurve.Affine
set_option maxHeartbeats 5000000

theorem firstVeluMarks {I K α : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)] [PerfectRing (ResidueField B) 3]
    (M : I ⊕ (I × Fin 4) → WeierstrassCurve B)
    (E : I ⊕ (I × Fin 4) → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I ⊕ (I × Fin 4) → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (M i).map B.toSubring.subtype = E i)
    (hd : ∀ i, (M i).map (residue B) = D i)
    (countE : TraceTorsionCount.{0} (ringChar K)) (count : TraceTorsionCount.{0} 3)
    (law : TraceGenericFiber (ResidueField B))
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic] (hu : U = ⟨0,0,0,-1,0⟩)
    (a : ResidueField B) (ha : a ^ 2 = -1) (mul : TraceMultiplyDegree 3 U.toAffine)
    (spec : α → WeierstrassCurve (ResidueField B)) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : I → α) (same : ∀ i, D (.inl i) = spec (z i))
    {P : I ⊕ (I × Fin 4) → Type} [∀ j, AddCommGroup (P j)]
    (ga : ∀ j, P j ≃+ (E j).toAffine.Point)
    (u : ∀ l : I × Fin 4, P (.inl l.1) →+ P (.inr l)) :
    let β := firstPeriodPointMaps (specialN7JEnd U hu a ha).val
      (firstPeriodPointW (specialN7ZetaEnd U hu).val)
    let src := fun i => (specialN7Identify (same i)).trans (specialN7Pick spec U hu ss (z i))
    let φ := fun l : I × Fin 4 => (ga (.inr l)).toAddMonoidHom.comp
      ((u l).comp (ga (.inl l.1)).symm.toAddMonoidHom)
    (∀ l, Finite (φ l).ker) →
    (∀ (r : ∀ j, (E j).toAffine.Point →+ (D j).toAffine.Point),
      (∀ j, TracePointResidue (B:=↥B) B.toSubring.subtype (residue B) (E j) (D j) (r j)) →
      ∀ l x, x ∈ (φ l).ker ↔ 4900 • x = 0 ∧ β l.2 (src l.1 (r (.inl l.1) x)) = 0) →
    (∀ l [Fintype (φ l).ker] [DecidableEq (φ l).ker], ∀ x, x ∉ (φ l).ker →
      affineCoords (E (.inr l)).toAffine (φ l x) false =
        (∑ h : (φ l).ker, affineCoords (E (.inl l.1)).toAffine (x+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:(φ l).ker), affineCoords (E (.inl l.1)).toAffine h.val false ∧
      affineCoords (E (.inr l)).toAffine (φ l x) true =
        ∑ h : (φ l).ker, affineCoords (E (.inl l.1)).toAffine (x+h.val) true) →
    ∃ targetMark : ∀ l, (D (.inr l)).toAffine.Point ≃+ U.toAffine.Point,
      ∀ r : ∀ j, (E j).toAffine.Point →+ (D j).toAffine.Point,
        (∀ j, TracePointResidue (B:=↥B) B.toSubring.subtype (residue B) (E j) (D j) (r j)) →
        ∀ l x, targetMark l (r (.inr l) (ga (.inr l) (u l x))) =
          β l.2 (src l.1 (r (.inl l.1) (ga (.inl l.1) x))) := by
  classical
  intro β src φ fin ker coords
  obtain ⟨r,sur,hr,good⟩ := firstPeriodIntegralFamily B M E D he hd countE count
  apply firstPeriodVeluConjugateMark (R:=↥B) B.toSubring.subtype (residue B) (D:=D) ga u src β
  intro l
  letI : Fintype (φ l).ker := @Fintype.ofFinite _ (fin l)
  letI : Infinite (D (.inl l.1)).toAffine.Point := infinite_affine_points _
  letI : CharP (D (.inl l.1)).toAffine.FunctionField 3 := trace_field_char 3 _
  exact firstVeluCanonical (R:=↥B) B.toSubring.subtype (residue B)
    (E (.inl l.1)) (E (.inr l)) (D (.inl l.1)) (D (.inr l))
    (r (.inl l.1)) (r (.inr l)) (hr _) (hr _) (sur _) (φ l).ker (good _)
    (φ l) rfl (coords l) law U hu a ha spec ss (z l.1) (same l.1) l.2 count mul (ker r hr l)

#print axioms firstVeluMarks
end Q484.Crystal.NeroFirstCopy
