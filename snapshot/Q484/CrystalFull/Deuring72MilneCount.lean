import Q484.Crystal.TraceCount
import Q484.Height.ComplexTorsion

namespace Q484.Crystal
open Q484.Height
universe u

/-- The dimension-one group structure in Milne, Abelian Varieties,
§8, Theorem 8.2 and Remark 8.4, over a separably closed field. -/
def Deuring72MilneBasis (p : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] [IsSepClosed F] [CharP F p],
    ∀ (E : WeierstrassCurve F) [E.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      Nonempty (killedBy d E.toAffine.Point ≃+ (ZMod d × ZMod d))

theorem deuring72_milne_count {p : ℕ} (basis : Deuring72MilneBasis.{u} p) :
    TraceTorsionCount.{u} p := by
  intro F _ _ _ _ E _ d hd hp
  obtain ⟨e⟩ := basis F E d hd hp
  exact complexTorsion_card_of_basis d e hd.ne'

theorem deuring72_milne_count_zero
    (basis : ∀ (F : Type u) [Field F] [DecidableEq F] [IsSepClosed F] [CharP F 0],
      ∀ (E : WeierstrassCurve F) [E.IsElliptic], ∀ d : ℕ, 0 < d →
        Nonempty (killedBy d E.toAffine.Point ≃+ (ZMod d × ZMod d))) :
    TraceTorsionCount.{u} 0 := by
  apply deuring72_milne_count
  intro F _ _ _ _ E _ d hd _
  exact basis F E d hd

end Q484.Crystal
