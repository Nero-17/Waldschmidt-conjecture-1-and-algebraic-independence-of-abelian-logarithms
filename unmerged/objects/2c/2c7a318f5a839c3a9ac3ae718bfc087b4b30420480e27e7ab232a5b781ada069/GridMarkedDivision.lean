import Q484.HeightFull.GridMarkedSecond

namespace Q484.Height.MarkedProjection
open Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
variable {I T : Type} [AddCommGroup T] {N : ℕ}
local notation "Idx" => (I ⊕ (Bool × Fin 2))

theorem gridMarkedOrbitDivision {E Γ : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
    (g : Γ) (m : ℕ) (P Q D : E) (fixed : g • P = P)
    (division : N • Q = P) (torsion : N • D = 0) (ρ : E →+ T) :
    N • ρ (g • (m • Q + D)) = m • ρ P := by
  rw [← map_nsmul,smul_comm N g,smul_add,smul_comm N m,division,torsion,
    add_zero,smul_comm g m,fixed,map_nsmul]

theorem gridMarkedDivision [LinearOrder I] {n : ℕ} [NeZero N]
    {L H : Type} [Field L] [Algebra L ℂ] [AddCommGroup H]
    (f : Col I (PairIndex I) ≃ Fin n) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (Λ quasi : ℤ × ℤ →+ ℂ) (y : Fin n → ZMod N)
    (B : Idx → L) (expV : (ℂ × ℂ) →+ T) (u : ℂ →+ H) (s : H → T) (inc : ℂ →+ T)
    (Y D : Idx → T) (division : ∀ i, N • Y (.inl i) = expV (z i,t i))
    (torsion : ∀ i, N • D i = 0) :
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) γ) (columnFlip ∘ f.symm)
    let p := fun j => (gridPoint (residuePoint y) j : ℂ)
    let m := (columnSplit I N (y ∘ f)).1.1.val
    (∀ i, s (u (A.z i p)) + inc (algebraMap L ℂ (B i)) =
      gridPeriodCount I m i • Y i + D i) →
    ∀ i, N • (s (u (A.z i p)) + inc (algebraMap L ℂ (B i))) =
      gridPeriodCount I m i • expV (Sum.elim z (fun _ => 0) i,Sum.elim t (fun _ => 0) i) := by
  intro A p m orbit i
  rw [orbit,smul_add,torsion,add_zero,smul_comm N]
  cases i with
  | inl i => rw [division]; rfl
  | inr a => simp [gridPeriodCount]

#print axioms gridMarkedOrbitDivision
#print axioms gridMarkedDivision
end Q484.Height.MarkedProjection
