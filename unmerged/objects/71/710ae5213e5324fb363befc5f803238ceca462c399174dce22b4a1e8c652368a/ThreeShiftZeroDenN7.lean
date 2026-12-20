import Q484.MixedSlots.ThreeShiftFixedDenN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy
open scoped Classical
attribute [local instance] jetAdditive
noncomputable section
theorem threeShiftZeroDenN7 {m k d : ℕ} {r b : ℝ} [NeZero (m^k)]
    {B V W : Type} [Fintype B]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (h : sourceLocalAt m k d (Fintype.card B + 2) r b)
    (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d) {C u H : ℝ}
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
    (q : ∀ w : W, ∀ i, ℂ →+ E (.inr w) i)
    (disc : ∀ w i, DiscreteTopology (q w i).ker)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u)
    (hH : H ≤ (m:ℝ)*r^C) :
    let D := threeShiftFixedPolesN7 (A:=fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)) (fun _ => {0})
    let c := Fintype.card B + 2
    let L := threeShiftPoleLabelsN7 D
    let P := fun (v : V) (l : L) (g : Multiplicative (Fin d → ZMod (m^k))) =>
      j v l.1 (threeShiftBettiReadN7 β place (m^k) (.inl v) l.1
        (threeShiftSlotProjN7 slot l.1 g))
    ∃ radius : V → ℝ, (∀ v, ‖((m^k:ℕ):M v)‖/2 ≤ radius v ∧ radius v < ‖((m^k:ℕ):M v)‖) ∧
    ∃ δ : W → L → ℝ, (∀ w l, 0 < δ w l) ∧
      ∃ hit : ∀ v, ∀ l : L, E v l.1 → Prop,
        (∀ v l y, hit (.inl v) l y ↔ threeShiftLongDiskN7 (model v l.1) (radius v) (j v l.1 (y))) ∧
        (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l.1 u = y ∧
          ‖u‖ ≤ δ w l / (3 * (m^k : ℕ))) ∧
    let excluded := fun v => Finset.univ.filter fun y : (Multiplicative (Fin d → ZMod (m^k))) =>
      ∃ l, hit v l (threeShiftBettiReadN7 β place (m^k) v l.1 (threeShiftSlotProjN7 slot l.1 y))
    let exc := fun v : V => excluded (.inl v)
    let bad := fun w : W => excluded (.inr w)
    let Z := (m:ℝ)*r^u/4
    let p := ⌈r^31⌉₊
    (∀ v g, g ∉ exc v → ∀ l : L, P v l g ≠ 0 ∧
      ‖((m^k:ℕ):M v)^2 * Q484.Crystal.affineCoords (model v l.1) (P v l g) false‖ ≤ 1 ∧
      ‖((m^k:ℕ):M v)^3 * Q484.Crystal.affineCoords (model v l.1) (P v l g) true‖ ≤ 1) ∧
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  intro D
  have hc : (∑ i : B, ({0} : Finset (WeierstrassCurve.Affine.Point
      ((curve (.inl i)).baseChange Ω))).card) + 2 = Fintype.card B + 2 := by simp
  have ha : ∀ v l, threeShiftPoleCenterN7 D place (fun _ _ => 0) v l = 0 := by
    intro v l
    rcases l with ⟨i, x, hx⟩
    have hx0 : x = 0 := by
      cases i <;> simpa [D, threeShiftFixedPolesN7] using hx
    subst x
    simp [threeShiftPoleCenterN7]
  have result := threeShiftFixedDenN7 β (fun _ => {0}) (by rw [hc]; exact h) slot place hp
    (fun _ _ => 0) model j hj integral q disc hC hu hH
  unfold D at ha
  simpa only [D, hc, ha, sub_zero] using result

#print axioms threeShiftZeroDenN7
end
end Q484.MixedSlots
