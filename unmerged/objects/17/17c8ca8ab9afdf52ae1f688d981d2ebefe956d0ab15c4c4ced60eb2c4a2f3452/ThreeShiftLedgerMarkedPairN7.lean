import Q484.MixedSlots.ThreeShiftMarkedPairN7
import Q484.MixedSlots.ThreeShiftBareCenterN7
import Q484.MixedSlots.ThreeShiftLedgerGoodN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair Classical
attribute [local instance] jetAdditive

private theorem markedPairRowsN7 {G I L : Type} [Add G]
    {X E Y : I → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (Y i)]
    (T : G → ∀ i, X i) (place : ∀ i, X i →+ E i) (j : ∀ i, E i →+ Y i)
    (slot : L → I) (a : ∀ l, E (slot l))
    (cover : ∀ i, ∃ l, slot l = i ∧ a l = 0)
    (n : ℕ) (kill : ∀ g i, n • T g i = 0)
    (x : G) (s exc bad : Finset G) (c : ℕ)
    (rows : ∃ t : Finset G, t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
      ∀ y ∈ t, x+y ∉ exc ∧ x+y ∉ bad ∧
        ∀ l, j (slot l) (place (slot l) (T (x+y) (slot l)) - a l) ≠ 0) :
    ∃ t : Finset G, t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
      ∀ y ∈ t, x+y ∉ exc ∧ x+y ∉ bad ∧
        ∀ i, T (x+y) i ≠ 0 ∧ n • T (x+y) i = 0 := by
  obtain ⟨t,ht,ct,h⟩ := rows
  have good := threeShiftLedgerGoodN7 (Equiv.refl G) T place j slot a cover x t
    (fun y hy l => (h y hy).2.2 l)
  exact ⟨t,ht,ct,fun y hy => ⟨(h y hy).1,(h y hy).2.1,fun i =>
    ⟨good y hy i,kill (x+y) i⟩⟩⟩

private noncomputable def markedPairTorsionReadN7
    {B K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (m k d : ℕ) [NeZero (m^k)] (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d)
    (g : Multiplicative (Fin d → ZMod (m^k))) (i : B ⊕ Fin 2) :
    WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) :=
  let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
  (((β i).basis (m^k) (NeZero.ne (m^k))).symm (z 0, z 1)).val

def threeShiftLedgerRetainedRowsN7
    {B V W K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (m k d : ℕ) [nz : NeZero (m^k)] (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d)
    (sample : Finset (Multiplicative (Fin d → ZMod (m^k))))
    (exc : V → Finset (Multiplicative (Fin d → ZMod (m^k))))
    (bad : W → Finset (Multiplicative (Fin d → ZMod (m^k)))) (c : ℕ) : Prop :=
  let torsion := markedPairTorsionReadN7 β m k d slot
  ∀ (v : V) (w : W) (x : Multiplicative (Fin d → ZMod (m^k)))
    (s : Finset (Multiplicative (Fin d → ZMod (m^k)))), s ⊆ sample →
    ∃ t : Finset (Multiplicative (Fin d → ZMod (m^k))), t ⊆ s ∧ s.card ≤ t.card + 2*c ∧
      ∀ y ∈ t, x+y ∉ exc v ∧ x+y ∉ bad w ∧
        ∀ i, torsion (x+y) i ≠ 0 ∧ (m^k : ℕ) • torsion (x+y) i = 0

set_option Elab.async false in
set_option maxHeartbeats 3200000 in
theorem threeShiftLedgerMarkedPairN7 {B V W T : Type} [Fintype B] [Fintype W]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (P₀ : ∀ i : B, WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω))
    {E : V ⊕ W → (B ⊕ Fin 2) → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (hp : ∀ v i, Function.Injective (place v i))
    (base : ∀ v i, E v i)
    (hpoint : ∀ v i, base v (.inl i) = place v (.inl i) (P₀ i))
    (hfixed : ∀ v i, base v (.inr i) = 0)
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
    ∀ (m k d : ℕ) [nz : NeZero (m^k)] (r b : ℝ),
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
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      threeShiftLedgerRetainedRowsN7 β m k d (nz := nz) slot sample exc bad c := by
  have initial := threeShiftMarkedPairN7 β P₀ place hp base
    model j hj integral period q Λ disc surj exactness range_eq η shift mark markB markC hm hf
  have marked := initial.1
  refine And.intro marked (And.intro initial.2.1 ?_)
  intro mb mc
  refine Exists.imp (fun δ hδ => ?_) initial.2.2
  refine Exists.imp (fun price hprice => ?_) hδ
  refine And.intro hprice.1 (And.intro hprice.2.1 (And.intro hprice.2.2.1 ?_))
  intro m k d inst r b src slot C u H hC hu hH D c L a P
  refine Exists.imp (fun radius hr => ?_) (hprice.2.2.2 m k d r b src slot C u H hC hu hH)
  refine And.intro hr.1 (Exists.imp (fun hit hh => ?_) hr.2)
  refine And.intro hh.1 (And.intro hh.2.1 ?_)
  intro excluded exc bad Z p
  have out := hh.2.2.1
  refine And.intro out (And.intro hh.2.2.2.1 (Exists.imp (fun sample hsamp => ?_) hh.2.2.2.2))
  have htail := hsamp.2.2.2.2.2
  refine And.intro hsamp.1 (And.intro hsamp.2.1 (And.intro hsamp.2.2.1 ?_))
  refine And.intro hsamp.2.2.2.1 (And.intro hsamp.2.2.2.2.1 ?_)
  refine And.intro htail.1 (And.intro htail.2 ?_)
  have centers := threeShiftBareCenterN7
    (A := fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω))
    (threeShiftMarkedPolesN7 P₀) P₀ marked place base hpoint hfixed
  unfold threeShiftLedgerRetainedRowsN7
  intro torsionRead v w x s hs
  have cover : ∀ i, ∃ l : L, l.1 = i ∧ a (.inl v) l = 0 := by
    intro i
    obtain ⟨l,hl⟩ := centers i
    exact ⟨⟨i,l⟩, rfl, hl (.inl v)⟩
  refine markedPairRowsN7 torsionRead (place (.inl v)) (j v)
    (fun l : L => l.1) (a (.inl v)) cover (m^k) ?_ x s (exc v) (bad w) c ?_
  · intro g i
    let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
    exact (((β i).basis (m^k) (NeZero.ne (m^k))).symm (z 0,z 1)).property
  exact threeShiftFixedRowN7
    (bound := fun v g (l : L) => P v l g ≠ 0)
    (fun v g hg l => (out v g hg l).1) htail.1 htail.2 v w x hs

#print axioms threeShiftLedgerMarkedPairN7
end Q484.MixedSlots




