import Q484.Crystal.ExceptionNeroCupKernel23
import Q484.Crystal.ExceptionNeroFirstVeluMarks
import Q484.Crystal.ExceptionNeroFirstVeluKerFiniteAt
import Q484.Crystal.ExceptionNeroFirstQuotientAction
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.CrystalFull Q484.Height IsLocalRing WeierstrassCurve.Affine
set_option maxHeartbeats 5000000
theorem cupDegree23 {I K α : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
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
    {G : I ⊕ (I × Fin 4) → Type} [∀ j, AddCommGroup (G j)]
    (ι : ∀ j, P j →+ G j) (inj : ∀ j, Function.Injective (ι j))
    (u : ∀ l : I × Fin 4, P (.inl l.1) →+ P (.inr l))
    (vc : ∀ l : I × Fin 4, G (.inl l.1) →+ G (.inr l))
    (compat : ∀ l x, ι (.inr l) (u l x) = vc l (ι (.inl l.1) x))
    (dual : ∀ l : I × Fin 4, G (.inr l) →+ G (.inl l.1))
    (degree : ∀ l x, dual l (vc l x) = firstDenominator l.2 ^ 2 • x) :
    let β := firstPeriodPointMaps (specialN7JEnd U hu a ha).val
      (firstPeriodPointW (specialN7ZetaEnd U hu).val)
    let src := fun i => (specialN7Identify (same i)).trans (specialN7Pick spec U hu ss (z i))
    let φ := fun l : I × Fin 4 => (ga (.inr l)).toAddMonoidHom.comp
      ((u l).comp (ga (.inl l.1)).symm.toAddMonoidHom)
    let r₀ := Classical.choose (firstPeriodIntegralFamily B M E D he hd countE count)
    (∀ l x, x ∈ (φ l).ker ↔ 4900 • x = 0 ∧ β l.2 (src l.1 (r₀ (.inl l.1) x)) = 0) →
    (∀ l [Fintype (φ l).ker] [DecidableEq (φ l).ker], ∀ x, x ∉ (φ l).ker →
      affineCoords (E (.inr l)).toAffine (φ l x) false =
        (∑ h : (φ l).ker, affineCoords (E (.inl l.1)).toAffine (x+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:(φ l).ker), affineCoords (E (.inl l.1)).toAffine h.val false ∧
      affineCoords (E (.inr l)).toAffine (φ l x) true =
        ∑ h : (φ l).ker, affineCoords (E (.inl l.1)).toAffine (x+h.val) true) →
    ∀ l, Nat.card (u l).ker = firstQuotientScale l.2 ^ 2 := by
  classical
  intro β src φ r₀ hker coords
  have hr₀ := (Classical.choose_spec (firstPeriodIntegralFamily B M E D he hd countE count)).2.1
  have fin : ∀ l, Finite (φ l).ker := fun l =>
    firstVeluKerFiniteAt countE (E (.inl l.1)) (φ l) (fun x hx => ((hker l x).mp hx).1)
  obtain ⟨tgt,mark⟩ := firstVeluMarks (I := I) (P := P)
    B M E D he hd countE count law U hu a ha mul spec ss z same ga u fin (by
      intro r hr l x
      have eq : r (.inl l.1) = r₀ (.inl l.1) :=
        AddMonoidHom.ext (fun y => congrFun (TracePointResidue.unique (B := ↥B)
          B.toSubring.subtype (residue B) (hr (.inl l.1)) (hr₀ (.inl l.1))) y)
      rw [eq]
      exact hker l x) coords
  let sb : ∀ j, (D j).toAffine.Point ≃+ U.toAffine.Point :=
    fun j => Sum.rec src tgt j
  exact cupKernel23 (I := I) (A := P) (G := G) B Sum.inl Sum.inr M E D he hd
    countE count U hu a ha ga sb ι inj u vc compat dual degree mark

#print axioms cupDegree23
end Q484.Crystal.NeroFirstCopy
