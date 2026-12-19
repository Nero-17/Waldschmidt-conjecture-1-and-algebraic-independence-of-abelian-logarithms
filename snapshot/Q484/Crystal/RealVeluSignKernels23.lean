import Q484.Crystal.RealVeluActualFour23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine

theorem firstDeuringRealVeluSignKernels23 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {G D : Type} [AddCommGroup G] [AddCommGroup D]
    (r : G →+ D) (src alt : D ≃+ U.toAffine.Point)
    (sign : ∀ y, alt y = src y ∨ alt y = -src y)
    (H : Fin 4 → AddSubgroup G) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
    (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) →
    (∀ j, Nat.card (H j) = firstDenominator j ^ 2) →
    (∀ j, ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
      ∀ x, (f x).val = r x.val) →
    (∀ j, ((β j).comp alt.toAddMonoidHom).ker = ((β j).comp src.toAddMonoidHom).ker) ∧
    (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (alt (r x)) = 0) ∧
    (∀ j, Nat.card (H j) = firstDenominator j ^ 2) ∧
    (∀ j, ∃ f : H j ≃+ ((β j).comp alt.toAddMonoidHom).ker,
      ∀ x, (f x).val = r x.val) := by
  intro ζ J β mem card lifts
  have zero (j : Fin 4) (y : D) : β j (alt y) = 0 ↔ β j (src y) = 0 := by
    rcases sign y with h | h
    · rw [h]
    · rw [h, map_neg, neg_eq_zero]
  have same (j : Fin 4) :
      ((β j).comp alt.toAddMonoidHom).ker = ((β j).comp src.toAddMonoidHom).ker := by
    ext y
    exact zero j y
  refine ⟨same, ?_, card, ?_⟩
  · intro j x
    rw [zero j (r x)]
    exact mem j x
  · intro j
    rw [same j]
    exact lifts j

#print axioms firstDeuringRealVeluSignKernels23
end Q484.Crystal.NeroFirstCopy
