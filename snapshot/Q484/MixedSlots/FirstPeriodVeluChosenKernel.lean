import Q484.MixedSlots.FirstPeriodIntegralFamily

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height IsLocalRing

theorem firstPeriodVeluChosenKernel {I K C : Type} [Field K] [IsAlgClosed K]
    [DecidableEq K] [AddCommGroup C] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (countD : TraceTorsionCount.{0} 3)
    (r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point)
    (good : ∀ i, ∃ e : killedBy 4900 (E i).toAffine.Point ≃+ killedBy 4900 (D i).toAffine.Point,
      ∀ x, (e x).val = r i x.val)
    (src : ∀ i, (D i).toAffine.Point ≃+ C) (β : Fin 4 → C →+ C) :
    ∃ H : ∀ l : I × Fin 4, AddSubgroup (E l.1).toAffine.Point,
      (∀ l, Finite (H l)) ∧
      (∀ l, H l ≤ killedBy 4900 (E l.1).toAffine.Point) ∧
      (∀ l x, x ∈ H l ↔ 4900 • x = 0 ∧ β l.2 (src l.1 (r l.1 x)) = 0) ∧
      ∀ (l : I × Fin 4) (T : Type) [AddCommGroup T] (q : (E l.1).toAffine.Point →+ T),
        q.ker = H l ↔ ∀ x, q x = 0 ↔ 4900 • x = 0 ∧ β l.2 (src l.1 (r l.1 x)) = 0 := by
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  let H := fun l : I × Fin 4 => killedBy 4900 (E l.1).toAffine.Point ⊓
    ((β l.2).comp ((src l.1).toAddMonoidHom.comp (r l.1))).ker
  have bound (l : I × Fin 4) : H l ≤ killedBy 4900 (E l.1).toAffine.Point := inf_le_left
  refine ⟨H, ?_, bound, fun _ _ => Iff.rfl, ?_⟩
  · intro l
    obtain ⟨e, _⟩ := good l.1
    have card : Nat.card (killedBy 4900 (E l.1).toAffine.Point) = 4900^2 :=
      (Nat.card_congr e.toEquiv).trans (countD _ (D l.1) 4900 (by decide) (by decide))
    letI : Finite (killedBy 4900 (E l.1).toAffine.Point) :=
      Nat.finite_of_card_ne_zero (card.trans_ne (by decide))
    exact Finite.of_injective (fun x : H l =>
      (⟨x.val, bound l x.property⟩ : killedBy 4900 (E l.1).toAffine.Point))
      (fun _ _ h => Subtype.ext (congrArg
        (fun y : killedBy 4900 (E l.1).toAffine.Point => y.val) h))
  · intro l T inst q
    constructor
    · intro h x
      change x ∈ q.ker ↔ x ∈ H l
      rw [h]
    · intro h
      exact SetLike.ext fun x => h x

#print axioms firstPeriodVeluChosenKernel
end Q484.MixedSlots
