import Q484.MixedSlots.FirstPeriodIntegralFamily
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1600000

theorem firstVeluKerFiniteAt {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [CharZero L]
    (count : TraceTorsionCount.{0} (ringChar L))
    (E : WeierstrassCurve L) [E.IsElliptic]
    {G : Type} [AddCommGroup G] (φ : E.toAffine.Point →+ G)
    (killed : ∀ x, x ∈ φ.ker → (4900 : ℕ) • x = 0) : Finite φ.ker := by
  rw [ringChar.eq L 0] at count
  have hc := count L E 4900 (by decide) (by decide)
  letI : Finite {x : E.toAffine.Point // (4900 : ℕ) • x = 0} :=
    Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  exact Finite.of_injective
    (fun x : φ.ker => (⟨x.val,killed x.val x.property⟩ : {x : E.toAffine.Point // (4900 : ℕ) • x = 0}))
    (fun x y h => Subtype.ext (congrArg (fun z : {x : E.toAffine.Point // (4900 : ℕ) • x = 0} => z.val) h))

#print axioms firstVeluKerFiniteAt
end Q484.Crystal.NeroFirstCopy
