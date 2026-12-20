import Q484.MixedSlots.ThreeShiftBareCenterN7
import Q484.MixedSlots.ThreeShiftFixedUniformN7
import Q484.MixedSlots.ThreeGridTowerMissN7
namespace Q484.MixedSlots
open Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
attribute [local instance] jetAdditive
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency true
theorem threeGridTowerBareN7 {B V W A K L : Type} [Fintype B]
    [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {E : B ⊕ Fin 2 → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) L)
    {m k d : ℕ} [NeZero (m^k)]
    (good : A → Prop) (t : Multiplicative (Fin d → ZMod (m^k)) ≃ A)
    (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d)
    {D : V ⊕ W → Type} [∀ v, Field (D v)]
    [∀ v, Algebra K (D v)] [∀ v, DecidableEq (D v)]
    (place : ∀ v, L →ₐ[K] D v)
    (moving : ∀ i : B, Finset (Point ((E (.inl i)).baseChange L)))
    (P : ∀ i : B, Point ((E (.inl i)).baseChange L)) (marked : ∀ i, P i ∈ moving i)
    (base : ∀ v i, Point ((E i).baseChange (D v)))
    (hm : ∀ v i, base v (.inl i) = Point.map (W':=E (.inl i)) (place v) (P i))
    (hf : ∀ v i, base v (.inr i) = 0)
    {R : V → Type} [∀ v, NormedField (R v)] [∀ v, IsUltrametricDist (R v)]
    [∀ v, CharZero (R v)] [∀ v, DecidableEq (R v)]
    (model : ∀ v, (B ⊕ Fin 2) → WeierstrassCurve.Affine (R v))
    (j : ∀ v i, Point ((E i).baseChange (D (.inl v))) →+ (model v i).Point)
    (radius : V → ℝ) (δ : ℝ) (hd : 0 < δ)
    (q : ∀ w : W, ∀ i, ℂ →+ Point ((E i).baseChange (D (.inr w)))) :
    let poles := threeShiftFixedPolesN7 (A:=fun i => Point ((E i).baseChange L)) moving
    let labels := threeShiftPoleLabelsN7 poles
    let center := threeShiftPoleCenterN7 poles
      (fun v i => Point.map (W':=E i) (place v)) base
    ∀ hit : ∀ v, ∀ l : labels, Point ((E l.1).baseChange (D v)) → Prop,
    (∀ v l y, hit (.inl v) l y ↔ threeShiftLongDiskN7 (model v l.1) (radius v)
      (j v l.1 (y - center (.inl v) l))) →
    (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l.1 u = y - center (.inr w) l ∧
      ‖u‖ ≤ δ / (3 * (m^k : ℕ))) →
    let excluded := fun v => Finset.univ.filter fun g : Multiplicative (Fin d → ZMod (m^k)) =>
      ∃ l, hit v l (threeShiftBettiPlaceN7 betti place (m^k) v l.1
        (threeShiftSlotProjN7 (m:=m) (k:=k) slot l.1 g))
    (∀ y, good y → ∃ v, t.symm y ∉ excluded v) →
    ∃ bare : ∀ v i, Point ((E i).baseChange (D v)) → Prop,
      (∀ v i, bare v i 0) ∧
      (∀ y, good y → ∀ i, ∃ v, ¬ bare v i
        (threeShiftBettiPlaceN7 betti place (m^k) v i (fun a => (t.symm y).toAdd (slot i a)))) ∧
      ∀ y, good y → ∀ i,
        (((betti i).basis (m^k) (NeZero.ne (m^k))).symm
          ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))).val ≠ 0 := by
  intro poles labels center hit hfin harch excluded outside
  have centers : ∀ i, ∃ l : ↥(poles i), ∀ v, center v ⟨i,l⟩ = 0 :=
    threeShiftBareCenterN7 (A:=fun i => Point ((E i).baseChange L))
      moving P marked (fun v i => Point.map (W':=E i) (place v)) base hm hf
  choose label hz using centers
  let bare := fun v i => hit v ⟨i,label i⟩
  have origin : ∀ v i, bare v i 0 := by
    intro v i
    cases v with
    | inl v =>
      apply (hfin v ⟨i,label i⟩ 0).mpr
      left
      rw [hz i (.inl v),sub_zero,map_zero]
    | inr w =>
      apply (harch w ⟨i,label i⟩ 0).mpr
      refine ⟨0,?_,?_⟩
      · rw [hz i (.inr w),sub_zero,map_zero]
      · rw [norm_zero]
        positivity
  have miss : ∀ y, good y → ∀ i, ∃ v, ¬ bare v i
      (threeShiftBettiPlaceN7 betti place (m^k) v i (fun a => (t.symm y).toAdd (slot i a))) := by
    intro y hy i
    obtain ⟨v,hv⟩ := outside y hy
    refine ⟨v,fun h => hv ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨i,label i⟩,h⟩⟩
  refine ⟨bare,origin,miss,?_⟩
  intro y hy i he
  obtain ⟨v,hv⟩ := miss y hy i
  apply hv
  change bare v i (Point.map (W':=E i) (place v)
    (((betti i).basis (m^k) (NeZero.ne (m^k))).symm
      ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))).val)
  rw [he,map_zero]
  exact origin v i
#print axioms threeGridTowerBareN7
end Q484.MixedSlots
