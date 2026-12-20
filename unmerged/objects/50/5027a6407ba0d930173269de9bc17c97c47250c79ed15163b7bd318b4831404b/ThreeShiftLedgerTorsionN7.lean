import Q484.MixedSlots.ThreeShiftZeroDenN7
import Q484.MixedSlots.ThreeShiftLedgerGoodN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy
open scoped Classical
attribute [local instance] jetAdditive
noncomputable section
set_option maxHeartbeats 1500000 in
theorem threeShiftLedgerTorsionN7 {m k d : ℕ} {r b : ℝ} [NeZero (m^k)]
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
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      let T := fun (g : Multiplicative (Fin d → ZMod (m^k))) (i : B ⊕ Fin 2) =>
        let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
        (((β i).basis (m^k) (NeZero.ne _)).symm (z 0, z 1)).val
      ∀ (v : V) (w : W) (x : Multiplicative (Fin d → ZMod (m^k))) (s : Finset _), s ⊆ sample →
        ∃ t : Finset _, t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
          ∀ y ∈ t, x+y ∉ exc v ∧ x+y ∉ bad w ∧
            ∀ i, T (x+y) i ≠ 0 ∧ (m^k : ℕ) • T (x+y) i = 0 := by
  intro D c L P
  obtain ⟨radius,hr,δ,hδ,hit,hf,ha,rest⟩ :=
    threeShiftZeroDenN7 β h slot place hp model j hj integral q disc hC hu hH
  refine ⟨radius,hr,δ,hδ,hit,hf,ha,?_⟩
  intro excluded exc bad Z p
  obtain ⟨out,sample,card,fees,ne,le,lower,finite,arch⟩ := rest
  refine ⟨out,sample,card,fees,ne,le,lower,finite,arch,?_⟩
  intro T v w x s hs
  obtain ⟨t,ht,ct,rows⟩ := threeShiftFixedRowN7
    (bound := fun v g (l : L) => P v l g ≠ 0)
    (fun v g hg l => (out v g hg l).1) finite arch v w x hs
  have cover : ∀ i : B ⊕ Fin 2, ∃ l : L, l.1 = i ∧ (0 : E (.inl v) l.1) = 0 := by
    intro i
    have hz : 0 ∈ D i := by cases i <;> simp [D, threeShiftFixedPolesN7]
    exact ⟨⟨i, 0, hz⟩, rfl, rfl⟩
  have good := threeShiftLedgerGoodN7 (Equiv.refl _) T (place (.inl v)) (j v)
    (fun l : L => l.1) (fun _ => 0) cover x t (by
      intro y hy l
      rw [sub_zero]
      exact (rows y hy).2.2 l)
  refine ⟨t, ht, ct, ?_⟩
  intro y hy
  refine ⟨(rows y hy).1, (rows y hy).2.1, ?_⟩
  intro i
  let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i (x+y)
  exact ⟨good y hy i, (((β i).basis (m^k) (NeZero.ne _)).symm (z 0,z 1)).property⟩

#print axioms threeShiftLedgerTorsionN7
end
end Q484.MixedSlots
