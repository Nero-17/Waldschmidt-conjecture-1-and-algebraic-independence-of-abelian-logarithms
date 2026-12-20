import Q484.SignedFull.SingleTowerLift43
import Q484.MixedFull.ProductJet

namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerGood44 {J G V F K : Type} [Fintype J] [Fintype G]
    [DecidableEq (J × G)] [Field F] [NormedField K]
    {R : ℝ} (hr : 8 ≤ R) (except : V → Finset G)
    (count : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card G)
    (v : V) (σ : F →+* K)
    (A U T : Matrix (J × G) (J × G) F)
    (D : Matrix (J × G) (J × G) K)
    {ε : ℝ} (hε : 0 ≤ ε)
    (close : ∀ i ∉ (Finset.univ (α := J)) ×ˢ except v, ∀ j, ‖σ (A i j) - D i j‖ ≤ ε)
    (c s : ℕ)
    (hu : ((1-U).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)))
    (ht : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card (J × G) : ℝ)*(2*(s:ℝ))) :
    ∃ Dstar : Matrix (J × G) (J × G) K,
      (∀ i j, i.2 ∉ except v → A.map σ i j = Dstar i j) ∧
      (∀ i j, ‖Dstar i j - D i j‖ ≤ ε) ∧
      ∀ lift : Matrix (J × G) (J × G) F,
        lift.rank ≤ ((A * U).map σ - Dstar + D * (1 - T.map σ)).rank →
        (lift.rank : ℝ)*R^31 ≤
          ((Fintype.card J * (Fintype.card G / ⌊R⌋₊^40) : ℕ) : ℝ)*R^31 +
          (Fintype.card (J × G) : ℝ)*(2*(c:ℝ)+2*(s:ℝ)) := by
  classical
  let Dstar : Matrix (J × G) (J × G) K :=
    fun i j => if i.2 ∈ except v then D i j else σ (A i j)
  have good : ∀ i j, i.2 ∉ except v → A.map σ i j = Dstar i j := by
    intro i j hi
    simp [Dstar, hi]
  refine ⟨Dstar, good, ?_, fun lift h => singleTowerLift43 hr except count v σ A U T lift
    Dstar D good h c s hu ht⟩
  intro i j
  by_cases hi : i.2 ∈ except v
  · simpa [Dstar, hi] using hε
  · rw [← good i j hi]
    exact close i (by simp [hi]) j

#print axioms singleTowerGood44
end Q484.CompareFull.Split
