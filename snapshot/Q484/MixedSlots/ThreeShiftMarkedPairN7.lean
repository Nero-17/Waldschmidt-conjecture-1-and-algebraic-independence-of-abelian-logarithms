import Q484.MixedSlots.ThreeShiftFixedUniformN7
import Q484.MixedSlots.ThreeShiftMarkedUniformN7
import Q484.MixedSlots.ThreeShiftFixedChosenN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair Classical
attribute [local instance] jetAdditive

private theorem markedPairCountN7 {B : Type} [Fintype B] {A : B → Type}
    [∀ i, Zero (A i)] [∀ i, DecidableEq (A i)] (point : ∀ i, A i) :
    (∑ i, ({0, point i} : Finset (A i)).card) + 2 ≤ 2 * Fintype.card B + 2 := by
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _i : B, (2:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.card_insert_le (0 : A i) {point i}).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

abbrev threeShiftMarkedPolesN7 {B : Type} {A : B → Type}
    [∀ i, Zero (A i)] [∀ i, DecidableEq (A i)] (point : ∀ i, A i) (i : B) :
    Finset (A i) := {0, point i}

theorem threeShiftMarkedPairN7 {B V W T : Type} [Fintype B] [Fintype W]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (P₀ : ∀ i : B, WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω))
    {E : V ⊕ W → (B ⊕ Fin 2) → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (hp : ∀ v i, Function.Injective (place v i))
    (base : ∀ v i, E v i)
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
    (mark : T) (markB markC : W → B → T → ℂ)
    (hm : ∀ w i, base (.inr w) (.inl i) = q w (.inl i) (markB w i mark))
    (hf : ∀ w i, base (.inr w) (.inr i) = 0) :
    (∀ i, P₀ i ∈ threeShiftMarkedPolesN7 P₀ i) ∧ ((∑ i, (threeShiftMarkedPolesN7 P₀ i).card) + 2 ≤ 2 * Fintype.card B + 2) ∧
    let mb : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markB w i mark) (fun _ => 0)
    let mc : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markC w i mark) (fun _ => 0)
    ∃ δ price : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ price ∧
    ∀ (m k d : ℕ) [NeZero (m^k)] (r b : ℝ),
    sourceLocalAt m k d ((∑ i, (threeShiftMarkedPolesN7 P₀ i).card) + 2) r b →
    ∀ (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d) (C u H : ℝ),
    0 ≤ C → C + 193 ≤ u → H ≤ (m:ℝ)*r^C →
    let D := threeShiftFixedPolesN7 (A:=fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)) (threeShiftMarkedPolesN7 P₀)
    let c := (∑ i, (threeShiftMarkedPolesN7 P₀ i).card) + 2
    let L := threeShiftPoleLabelsN7 D
    let a := threeShiftPoleCenterN7 D place base
    let P := fun (v : V) (l : L) (g : Multiplicative (Fin d → ZMod (m^k))) =>
      j v l.1 (threeShiftBettiReadN7 β place (m^k) (.inl v) l.1
        (threeShiftSlotProjN7 slot l.1 g) - a (.inl v) l)
    ∃ radius : V → ℝ, (∀ v, ‖((m^k:ℕ):M v)‖/2 ≤ radius v ∧ radius v < ‖((m^k:ℕ):M v)‖) ∧

      ∃ hit : ∀ v, ∀ l : L, E v l.1 → Prop,
        (∀ v l y, hit (.inl v) l y ↔ threeShiftLongDiskN7 (model v l.1) (radius v) (j v l.1 (y - a (.inl v) l))) ∧
        (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l.1 u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ / (3 * (m^k : ℕ))) ∧
    let excluded := fun v => Finset.univ.filter fun y : (Multiplicative (Fin d → ZMod (m^k))) =>
      ∃ l, hit v l (threeShiftBettiReadN7 β place (m^k) v l.1 (threeShiftSlotProjN7 slot l.1 y))
    let exc := fun v : V => excluded (.inl v)
    let bad := fun w : W => excluded (.inr w)
    let Z := (m:ℝ)*r^u/4
    let p := ⌈r^31⌉₊
    (∀ v g, g ∉ exc v → ∀ l : L, P v l g ≠ 0 ∧
      ‖((m^k:ℕ):M v)^2 * Q484.Crystal.affineCoords (model v l.1) (P v l g) false‖ ≤ 1 ∧
      ‖((m^k:ℕ):M v)^3 * Q484.Crystal.affineCoords (model v l.1) (P v l g) true‖ ≤ 1) ∧
    (∀ w g, g ∉ bad w → ∀ i, ∀ z : ℂ,
      q w i z = threeShiftBettiReadN7 β place (m^k) (.inr w) i (threeShiftSlotProjN7 slot i g) →
      ∀ v : (period w i).lattice.toAddSubgroup, v.val = (m^k : ℕ) • z →
      ∀ coord : Fin 3, ‖(![η w i v/(m^k : ℕ) + mc w i - tracePeriodZeta (period w i) (z+mb w i),
        ℘[period w i] (z+mb w i), ℘'[period w i] (z+mb w i)] : Fin 3 → ℂ) coord‖ ≤
        price * (((m^k : ℕ) : ℝ)^3)) ∧
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  refine And.intro (fun i => Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
    (And.intro (markedPairCountN7 P₀) ?_)
  exact threeShiftFixedUniformN7 β (threeShiftMarkedPolesN7 P₀)
    (fun i => Finset.mem_insert_self _ _) place hp base
    model j hj integral period q Λ disc surj exactness range_eq η shift mark markB markC hm hf
#print axioms threeShiftMarkedPairN7
end Q484.MixedSlots
