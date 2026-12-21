import Q484.MixedSlots.ThreeShiftZeroTorsionN7
import Q484.MixedSlots.ThreeShiftLedgerDiagonalN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.ChartPhysical Q484.Crystal
open NumberField Q484.Local Q484.Smooth Q484.Division Q484.CrystalFull Q484.Mixed Q484.FourierCut
open scoped NumberField PeriodPair Classical
attribute [local instance] jetAdditive

set_option maxHeartbeats 2600000 in
theorem threeShiftZeroDiagonalN7 {B V W Tmark : Type} [Fintype B] [Fintype W]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    {E : V ⊕ W → (B ⊕ Fin 2) → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (hp : ∀ v i, Function.Injective (place v i))
    {M : V → Type} [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)]
    [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, (B ⊕ Fin 2) → WeierstrassCurve.Affine (M v))
    (j : ∀ v l, E (.inl v) l →+ (model v l).Point)
    (hj : ∀ v l, Function.Injective (j v l))
    (integral : ∀ v l, ‖(model v l).a₁‖ ≤ 1 ∧ ‖(model v l).a₂‖ ≤ 1 ∧ ‖(model v l).a₃‖ ≤ 1 ∧
      ‖(model v l).a₄‖ ≤ 1 ∧ ‖(model v l).a₆‖ ≤ 1)
    (period : W → (B ⊕ Fin 2) → PeriodPair) (q : ∀ w : W, ∀ i, ℂ →+ E (.inr w) i)
    (Λ : W → (B ⊕ Fin 2) → ℤ × ℤ →+ ℂ)
    (disc : ∀ w i, DiscreteTopology (q w i).ker)
    (surj : ∀ w i, Function.Surjective (q w i))
    (exactness : ∀ w i z, q w i z = 0 ↔ z ∈ Set.range (Λ w i))
    (range_eq : ∀ w i, Set.range (Λ w i) = ((period w i).lattice : Set ℂ))
    (η : ∀ w i, (period w i).lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ w i, ∀ t ∉ (period w i).lattice, ∀ p : (period w i).lattice.toAddSubgroup,
      tracePeriodZeta (period w i) (t + p.val) = tracePeriodZeta (period w i) t + η w i p)
    (mark : Tmark) :
let moving := fun i : B => ({0} : Finset (WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω)))
    let base : ∀ v i, E v i := fun _ _ => 0
    ∃ δ price : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ price ∧
    ∀ (m k d : ℕ) [NeZero (m^k)] (r b : ℝ),
    sourceLocalAt m k d ((∑ i, (moving i).card) + 2) r b → True := by
  sorry

end Q484.MixedSlots
