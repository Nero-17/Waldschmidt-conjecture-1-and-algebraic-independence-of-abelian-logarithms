import Q484.HeightFull.GridPeriodLog
import Q484.Height.ComplexEmbedding

namespace Q484.Height.MarkedProjection
open WeierstrassCurve.Affine Q484.Crystal Q484.Mixed ComplexFactor
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
local notation "Pt" => Point (W.baseChange L)
local notation "Idx" => (I ⊕ (Bool × Fin 2))

theorem gridOrbitPoint
    (f : Col I (PairIndex I) ≃ Fin n) (z : I → ℂ)
    (Λ : ℤ × ℤ →+ ℂ) (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (y : Fin n → ZMod N) (Q : Idx → Pt)
    (orbit : ∀ i : I, complexPointEmbedding W L (Q (.inl i)) =
      u ((columnSplit I N (y ∘ f)).1.1.val • (z i / N) +
        Λ (gridPeriodLift f y (.inl i)) / N))
    (torsion : ZMod N × ZMod N → Pt)
    (period : ∀ v : ℤ × ℤ, complexPointEmbedding W L (torsion (v.1,v.2)) = u (Λ v / N))
    (pure : ∀ a : Bool × Fin 2,
      let x := columnSplit I N (y ∘ f)
      let M := if a.1 then x.2.2 else x.2.1
      Q (.inr a) = torsion (M 0 a.2,M 1 a.2)) :
    let k := gridPeriodCount I (columnSplit I N (y ∘ f)).1.1.val
    let Z := fun i => ((k i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (gridPeriodLift f y i)) / N
    ∀ i, u (Z i) = complexPointEmbedding W L (Q i) := by
  intro k Z i
  cases i with
  | inl i =>
    rw [orbit]
    simp only [Z,k,gridPeriodCount,Sum.elim_inl,add_div,mul_div_assoc,nsmul_eq_mul]
  | inr a =>
    have ha := gridPeriodLift_mod f y (.inr a)
    simp only [Sum.elim_inr] at ha
    have hh := congrArg torsion ha
    rw [pure, ← hh,period]
    simp [Z,k,gridPeriodCount]

#print axioms gridOrbitPoint
end Q484.Height.MarkedProjection

