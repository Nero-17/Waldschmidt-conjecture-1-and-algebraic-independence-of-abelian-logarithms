import Q484.MixedSlots.ThreeShiftZeroArchN7
import Q484.MixedSlots.ThreeShiftLedgerPlaceTorsionN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.ChartPhysical Q484.Crystal
open NumberField
open scoped PeriodPair Classical
attribute [local instance] jetAdditive

private theorem zeroTorsionTransferN7 {I J : Type} {A : I → Type} {E : J → I → Type}
    [∀ i, AddCommGroup (A i)] [∀ e i, AddCommGroup (E e i)]
    (place : ∀ e i, A i →+ E e i) (hp : ∀ e i, Function.Injective (place e i))
    (w : J) (x : ∀ i, A i) (n : ℕ) (nz : ∀ i, place w i (x i) ≠ 0)
    (kill : ∀ i, n • x i = 0) :
    (∀ i, x i ≠ 0 ∧ n • x i = 0) ∧
      ∀ e i, place e i (x i) ≠ 0 ∧ n • place e i (x i) = 0 := by
  have hx : ∀ i, x i ≠ 0 := fun i h => nz i ((congrArg (place w i) h).trans (map_zero _))
  refine ⟨fun i => ⟨hx i, kill i⟩, fun e i => ⟨fun h => hx i (hp e i (h.trans (map_zero _).symm)), ?_⟩⟩
  rw [← map_nsmul, kill i, map_zero]

def threeShiftZeroRetainedRowsN7
    {B V W K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i : B ⊕ Fin 2, CurveBetti (curve i) Ω)
    {E : V ⊕ W → (B ⊕ Fin 2) → Type} [∀ (v : V ⊕ W) (i : B ⊕ Fin 2), AddCommGroup (E v i)]
    (place : ∀ (v : V ⊕ W) (i : B ⊕ Fin 2), WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (m k d : ℕ) [nz : NeZero (m^k)] (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d)
    (sample : Finset (Multiplicative (Fin d → ZMod (m^k))))
    (exc : V → Finset (Multiplicative (Fin d → ZMod (m^k))))
    (bad : W → Finset (Multiplicative (Fin d → ZMod (m^k)))) (c : ℕ) : Prop :=
      let pointAt := fun (g : Multiplicative (Fin d → ZMod (m^k))) (i : B ⊕ Fin 2) =>
        let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
        (((β i).basis (m^k) (NeZero.ne (m^k))).symm (z 0, z 1)).val
      ∀ (v : V) (w : W) (x : Multiplicative (Fin d → ZMod (m^k))) (s : Finset (Multiplicative (Fin d → ZMod (m^k)))), s ⊆ sample →
        ∃ t : Finset (Multiplicative (Fin d → ZMod (m^k))), t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
          ∀ y ∈ t, x+y ∉ exc v ∧ x+y ∉ bad w ∧
            (∀ i, pointAt (x+y) i ≠ 0 ∧ (m^k : ℕ) • pointAt (x+y) i = 0) ∧
            ∀ e i, place e i (pointAt (x+y) i) ≠ 0 ∧ (m^k : ℕ) • place e i (pointAt (x+y) i) = 0

set_option Elab.async true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 3600000 in
set_option autoImplicit false in
theorem threeShiftZeroTorsionN7 {B V W T : Type} [Fintype B] [Fintype W]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i : B ⊕ Fin 2, CurveBetti (curve i) Ω)
    {E : V ⊕ W → (B ⊕ Fin 2) → Type} [∀ (v : V ⊕ W) (i : B ⊕ Fin 2), AddCommGroup (E v i)]
    (place : ∀ (v : V ⊕ W) (i : B ⊕ Fin 2), WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (hp : ∀ (v : V ⊕ W) (i : B ⊕ Fin 2), Function.Injective (place v i))
    {M : V → Type} [∀ (v : V), NormedField (M v)] [∀ (v : V), IsUltrametricDist (M v)]
    [∀ (v : V), CharZero (M v)] [∀ (v : V), DecidableEq (M v)]
    (model : ∀ (v : V), (B ⊕ Fin 2) → WeierstrassCurve.Affine (M v))
    (j : ∀ (v : V) (l : B ⊕ Fin 2), E (.inl v) l →+ (model v l).Point)
    (hj : ∀ (v : V) (l : B ⊕ Fin 2), Function.Injective (j v l))
    (integral : ∀ (v : V) (l : B ⊕ Fin 2), ‖(model v l).a₁‖ ≤ 1 ∧ ‖(model v l).a₂‖ ≤ 1 ∧ ‖(model v l).a₃‖ ≤ 1 ∧
      ‖(model v l).a₄‖ ≤ 1 ∧ ‖(model v l).a₆‖ ≤ 1)
    (period : W → (B ⊕ Fin 2) → PeriodPair) (q : ∀ (w : W) (i : B ⊕ Fin 2), ℂ →+ E (.inr w) i)
    (Λ : W → (B ⊕ Fin 2) → ℤ × ℤ →+ ℂ)
    (disc : ∀ (w : W) (i : B ⊕ Fin 2), DiscreteTopology (q w i).ker)
    (surj : ∀ (w : W) (i : B ⊕ Fin 2), Function.Surjective (q w i))
    (exactness : ∀ (w : W) (i : B ⊕ Fin 2) (z : ℂ), q w i z = 0 ↔ z ∈ Set.range (Λ w i))
    (range_eq : ∀ (w : W) (i : B ⊕ Fin 2), Set.range (Λ w i) = ((period w i).lattice : Set ℂ))
    (η : ∀ (w : W) (i : B ⊕ Fin 2), (period w i).lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ (w : W) (i : B ⊕ Fin 2), ∀ t ∉ (period w i).lattice, ∀ p : (period w i).lattice.toAddSubgroup,
      tracePeriodZeta (period w i) (t + p.val) = tracePeriodZeta (period w i) t + η w i p)
    (mark : T) :
    let moving := fun i : B => ({0} : Finset (WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω)))\n    let base : ∀ (v : V ⊕ W) (i : B ⊕ Fin 2), E v i := fun _ _ => 0\n    True := by\n  trivial
  intro moving base
  have harch := threeShiftZeroArchN7 β place hp model j hj integral period q Λ disc surj exactness range_eq η shift mark
  dsimp [threeShiftZeroArchN7, threeShiftFixedArchLiftN7] at harch
  rcases harch with ⟨δ,price,hd,h1,hp1,h⟩
  refine ⟨δ,price,hd,h1,hp1,?_⟩
  intro m k d inst r b src slot C u H hC hu hH D c L a P
  obtain ⟨radius,hr,hit,hf₀,ha,rest⟩ := h m k d r b src slot C u H hC hu hH
  refine ⟨radius,hr,hit,hf₀,ha,?_⟩
  intro excluded exc bad Z p
  obtain ⟨out,nz,archRead,lift,cap,sample,card,fees,ne,le,lower,finite,arch⟩ := rest
  refine ⟨out,nz,archRead,lift,cap,sample,card,fees,ne,le,lower,finite,arch,?_⟩
  unfold threeShiftZeroRetainedRowsN7
  intro pointAt v w x s hs
  obtain ⟨t,ht⟩ := threeShiftFixedRowN7
    (bound := fun v g (l : L) => P v l g ≠ 0)
    (fun v g hg l => (out v g hg l).1) finite arch v w x hs
  refine ⟨t,ht.1,ht.2.1,?_⟩
  intro y hy
  have row := ht.2.2 y hy
  refine ⟨row.1,row.2.1,zeroTorsionTransferN7 place hp (.inr w) (pointAt (x+y))
    (m^k) (nz w (x+y) row.2.1) ?_⟩
  intro i
  let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i (x+y)
  exact (((β i).basis (m^k) (NeZero.ne _)).symm (z 0,z 1)).property

#print axioms threeShiftZeroTorsionN7
end Q484.MixedSlots
