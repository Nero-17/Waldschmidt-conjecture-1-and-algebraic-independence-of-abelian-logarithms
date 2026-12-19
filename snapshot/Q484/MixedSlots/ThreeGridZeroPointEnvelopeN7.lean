import Q484.MixedSlots.ThreeGridIntegralCostN6
import Q484.CrystalFull.DescendThreePeriodsN7
import Q484.CrystalFull.DescendThreeBaseIntegralN7
import Q484.CrystalFull.DescendThreeSlopeN7

namespace Q484.ChartPhysical
open Q484.Height Q484.Crystal Q484.CrystalFull Q484.Local
open scoped Classical PeriodPair

noncomputable def threeGridZeroPointN7 {ι K A : Type} [Field K] [DecidableEq K]
    (E : ι → WeierstrassCurve K) (beta : ∀ i, (E i).toAffine.Point → K)
    (T : A → ∀ i, (E i).toAffine.Point) (y : A) (a : ι × Fin 3) : K :=
  if T y a.1 = 0 then 0 else
    let x := affineCoords (E a.1).toAffine (T y a.1) false
    let v := affineCoords (E a.1).toAffine (T y a.1) true
    ![beta a.1 (T y a.1), x + (E a.1).b₂/12, 2*v + (E a.1).a₁*x + (E a.1).a₃] a.2

set_option maxHeartbeats 2800000 in
theorem threeGridZeroPointEnvelopeN7 {ι F : Type} [Fintype ι] [Field F] [NumberField F]
    (V : ι → WeierstrassCurve F)
    (input : ∀ i (σ : F →+* ℂ), ∃ L, SignedPointPeriod ((V i).map σ) L)
    (hw : ∀ i, IsIntegral ℤ (V i).a₁ ∧ IsIntegral ℤ (V i).a₂ ∧ IsIntegral ℤ (V i).a₃ ∧
      IsIntegral ℤ (V i).a₄ ∧ IsIntegral ℤ (V i).a₆) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [DecidableEq K] (N : ℕ) [NeZero N],
    let E := fun i => (V i).baseChange K
    ∀ (basis : ∀ i, killedBy N (E i).toAffine.Point ≃+ ZMod N × ZMod N),
    ∃ beta : ∀ i, (E i).toAffine.Point → K,
    (∀ i, JetModelSlopeLaw (E i) (E i) (AddEquiv.refl (killedBy N (E i).toAffine.Point)) (beta i)) ∧
    ∀ (A : Type) (T : A → ∀ i, (E i).toAffine.Point), (∀ y i, N • T y i = 0) →
    jointEnvelope (fun t => ∃ y a, threeGridZeroPointN7 E beta T y a = t)
      (Real.log ((12*N^4:ℕ):ℝ) + Real.log (2*(C*N)^3)) := by
  obtain ⟨periods, per⟩ := descendThreePeriodsN7 V input
  obtain ⟨C, hC, cost⟩ := threeGridIntegralCostN6 periods
  refine ⟨C, hC, ?_⟩
  intro K _ _ _ _ N _ E basis
  have card (i : ι) : Nat.card {P : (E i).toAffine.Point // N • P = 0} = N^2 := by
    change Nat.card (killedBy N (E i).toAffine.Point) = _
    rw [Nat.card_congr (basis i).toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
      ZMod.card, pow_two]
  choose beta law using fun i => descendThreeSlopeN7 (V i) (input i) K N (NeZero.pos N) (card i)
  refine ⟨beta, law, ?_⟩
  intro A T ht
  refine (cost N (NeZero.pos N) E E (fun i => AddEquiv.refl _) beta
    (threeGridZeroPointN7 E beta T) law card (per K) ?_ (descendThreeBaseIntegralN7 V hw K)).2.2
  intro y i
  by_cases h : T y i = 0
  · left
    intro j
    simp only [threeGridZeroPointN7, h, if_true]
  · right
    refine ⟨T y i, ht y i, h, ?_⟩
    intro x a j
    have eq : jetLabelPoint (AddEquiv.refl (killedBy N (E i).toAffine.Point)) (T y i) = T y i := by
      rw [jetLabelPoint_val _ _ (ht y i)]
      rfl
    dsimp only [threeGridZeroPointN7, x, a]
    rw [if_neg h, eq]

#print axioms threeGridZeroPointEnvelopeN7
end Q484.ChartPhysical
