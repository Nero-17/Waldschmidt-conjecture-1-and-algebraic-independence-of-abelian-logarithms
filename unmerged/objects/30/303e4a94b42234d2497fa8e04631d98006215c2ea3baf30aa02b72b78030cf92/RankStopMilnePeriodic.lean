import Q484.HeightFull.TowerDivision
import Q484.Height.PeriodReduction
namespace Q484.HeightFull
open Q484.Height WeierstrassCurve.Affine

theorem rankStopMilnePeriodic {K L X : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [AddCommGroup X]
    (W : WeierstrassCurve.Affine K)
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (identify : X ≃+ Point (W.baseChange L)) (N : ℕ) [NeZero N] :
    Function.Surjective (fun a : X => N • a) ∧
      Nonempty (killedBy N X ≃+ ZMod N × ZMod N) := by
  have hn := NeZero.ne N
  constructor
  · intro a
    obtain ⟨y,hy⟩ := divisionOfPeriods W exp Λ hexp hinj exactness N
      (Nat.pos_of_ne_zero hn) (identify a)
    refine ⟨identify.symm y, identify.injective ?_⟩
    rw [map_nsmul,identify.apply_symm_apply]
    exact hy
  · let e : killedBy N X ≃+ killedBy N (Point (W.baseChange L)) :=
      { toFun := fun a => ⟨identify a.val, by
          change N • identify a.val = 0
          rw [← map_nsmul, show N • a.val = 0 from a.property, map_zero]⟩
        invFun := fun b => ⟨identify.symm b.val, by
          change N • identify.symm b.val = 0
          rw [← map_nsmul, show N • b.val = 0 from b.property, map_zero]⟩
        left_inv := fun a => Subtype.ext (identify.symm_apply_apply a.val)
        right_inv := fun b => Subtype.ext (identify.apply_symm_apply b.val)
        map_add' := fun a b => Subtype.ext (map_add identify a.val b.val) }
    exact ⟨e.trans (algebraicBettiBasis W L exp Λ hexp hinj exactness N hn
      (torsionCountOfPeriods W exp Λ hexp hinj exactness N hn))⟩

#print axioms rankStopMilnePeriodic
end Q484.HeightFull
