import Q484.MixedSlots.ThreeShiftFixedArchReadN7
import Q484.MixedSlots.ThreeGridTripleShiftLiftN7
import Q484.MixedSlots.ThreeShiftFixedReadN7
import Q484.MixedSlots.ThreeGridArchExceptionalN7
import Q484.MixedSlots.ThreeShiftFixedUniformN7
import Q484.MixedSlots.ThreeShiftMarkedUniformN7
import Q484.MixedSlots.ThreeShiftFixedChosenN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.ChartPhysical Q484.Crystal
open NumberField
open scoped PeriodPair Classical
attribute [local instance] jetAdditive

theorem threeShiftFixedArchLiftN7 {B V W T : Type} [Fintype B] [Fintype W]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (moving : ∀ i : B, Finset (WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω)))
    (origin : ∀ i, 0 ∈ moving i)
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
    let mb : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markB w i mark) (fun _ => 0)
    let mc : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markC w i mark) (fun _ => 0)
    ∃ δ price : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ price ∧
    ∀ (m k d : ℕ) [NeZero (m^k)] (r b : ℝ),
    sourceLocalAt m k d ((∑ i, (moving i).card) + 2) r b →
    ∀ (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d) (C u H : ℝ),
    0 ≤ C → C + 193 ≤ u → H ≤ (m:ℝ)*r^C →
    let D := threeShiftFixedPolesN7 (A:=fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)) moving
    let c := (∑ i, (moving i).card) + 2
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
      ∀ j : Fin 3, ‖(![η w i v/(m^k : ℕ) + mc w i - tracePeriodZeta (period w i) (z+mb w i),
        ℘[period w i] (z+mb w i), ℘'[period w i] (z+mb w i)] : Fin 3 → ℂ) j‖ ≤
        price * (((m^k : ℕ) : ℝ)^3)) ∧
    (∀ w g, g ∉ bad w → ∀ i,
      ∃ z : ℂ, ∃ v : (period w i).lattice.toAddSubgroup,
      q w i z = threeShiftBettiReadN7 β place (m^k) (.inr w) i (threeShiftSlotProjN7 slot i g) ∧
      v.val = (m^k : ℕ) • z ∧
      let triple : Fin 3 → ℂ := ![η w i v/(m^k : ℕ) + mc w i - tracePeriodZeta (period w i) (z+mb w i),
        ℘[period w i] (z+mb w i), ℘'[period w i] (z+mb w i)]
      (∀ j, ‖triple j‖ ≤ price * (((m^k : ℕ) : ℝ)^3)) ∧
      ∀ (φ : Ω →+* ℂ) (value : Fin 3 → Ω), (∀ j, φ (value j) = triple j) →
        ∀ j, ‖φ (value j)‖ ≤ price * (((m^k : ℕ) : ℝ)^3)) ∧
    (∀ (F A : Type) [Field F] [NumberField F]
      (loc : InfinitePlace F → W)
      (row : InfinitePlace F → A → Multiplicative (Fin d → ZMod (m^k)))
      (x : A → (B ⊕ Fin 2) × Fin 3 → F) (envelope : A → InfinitePlace F → ℝ),
      (∀ v y, row v y ∈ bad (loc v) →
        1 ≤ envelope y v ∧ ∀ a, ‖v.embedding (x y a)‖ ≤ envelope y v) →
      (∀ v y, row v y ∉ bad (loc v) → ∀ i,
        ∃ z : ℂ, q (loc v) i z = threeShiftBettiReadN7 β place (m^k) (.inr (loc v)) i
          (threeShiftSlotProjN7 slot i (row v y)) ∧
        ∃ t : (period (loc v) i).lattice.toAddSubgroup, t.val = (m^k : ℕ) • z ∧
        ∀ j : Fin 3, v.embedding (x y (i, (![2,0,1] : Fin 3 → Fin 3) j)) =
          (![η (loc v) i t/(m^k : ℕ) + mc (loc v) i -
            tracePeriodZeta (period (loc v) i) (z+mb (loc v) i),
            ℘[period (loc v) i] (z+mb (loc v) i),
            ℘'[period (loc v) i] (z+mb (loc v) i)] : Fin 3 → ℂ) j) →
      (∀ v y, row v y ∉ bad (loc v) → ∀ i,
        ∀ z : ℂ, q (loc v) i z = threeShiftBettiReadN7 β place (m^k) (.inr (loc v)) i
          (threeShiftSlotProjN7 slot i (row v y)) →
        ∀ t : (period (loc v) i).lattice.toAddSubgroup, t.val = (m^k : ℕ) • z →
        z + mb (loc v) i ∉ (period (loc v) i).lattice ∧
        ∀ j : Fin 3, v.embedding (x y (i, (![2,0,1] : Fin 3 → Fin 3) j)) =
          (![η (loc v) i t/(m^k : ℕ) + mc (loc v) i -
            tracePeriodZeta (period (loc v) i) (z+mb (loc v) i),
            ℘[period (loc v) i] (z+mb (loc v) i),
            ℘'[period (loc v) i] (z+mb (loc v) i)] : Fin 3 → ℂ) j) ∧
      let cap := fun y v => if row v y ∈ bad (loc v) then envelope y v
        else max 1 (price * (((m^k : ℕ) : ℝ)^3))
      (∀ y v, 1 ≤ cap y v) ∧
      (∀ (v : InfinitePlace F) y a, ‖v.embedding (x y a)‖ ≤ cap y v) ∧
      (∀ (v : InfinitePlace F) y, row v y ∉ bad (loc v) → ∀ a,
        ‖v.embedding (x y a)‖ ≤ price * (((m^k : ℕ) : ℝ)^3)) ∧
      (∀ (v : InfinitePlace F) y a, ‖v.embedding (x y a)‖ ≤
        max (envelope y v) (price * (((m^k : ℕ) : ℝ)^3)))) ∧
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  intro mb mc
  obtain ⟨δ,price,hd,h1,hp1,h⟩ := threeShiftFixedArchReadN7 β moving origin place hp base
    model j hj integral period q Λ disc surj exactness range_eq η shift mark markB markC hm hf
  refine ⟨δ,price,hd,h1,hp1,?_⟩
  intro m k d inst r b src slot C u H hC hu hH D c L a P
  obtain ⟨radius,hr,hit,hf₀,ha,rest⟩ := h m k d r b src slot C u H hC hu hH
  refine ⟨radius,hr,hit,hf₀,ha,?_⟩
  intro excluded exc bad Z p
  refine ⟨rest.1,rest.2.1,rest.2.2.1,?_,rest.2.2.2.2⟩
  intro F A fieldF numberF loc row x envelope exception coords
  refine ⟨?_,rest.2.2.2.1 F A loc row x envelope exception coords⟩
  intro v y hy i z hz t ht
  obtain ⟨z₀,hz₀,t₀,ht₀,eq⟩ := coords v y hy i
  have ker (s : ℂ) : q (loc v) i s = 0 ↔ s ∈ (period (loc v) i).lattice := by
    change q (loc v) i s = 0 ↔ s ∈ ((period (loc v) i).lattice : Set ℂ)
    rw [← range_eq (loc v) i, exactness]
  have reg : z₀ + mb (loc v) i ∉ (period (loc v) i).lattice := by
    intro hmem
    have hzero := (ker _).mpr hmem
    rw [map_add,hz₀] at hzero
    obtain ⟨l,_,hc⟩ := threeShiftMarkedCenterN7
      (A := fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω))
      moving origin place base (.inr (loc v)) (q (loc v)) mark (markB (loc v))
      (hm (loc v)) (hf (loc v)) i
    apply hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,l⟩,?_⟩
    apply (ha (loc v) ⟨i,l⟩ _).mpr
    refine ⟨0,?_,?_⟩
    · change q (loc v) i 0 = threeShiftBettiReadN7 β place (m^k) (.inr (loc v)) i
        (threeShiftSlotProjN7 slot i (row v y)) - a (.inr (loc v)) ⟨i,l⟩
      have center : a (.inr (loc v)) ⟨i,l⟩ = -(q (loc v) i (mb (loc v) i)) := hc
      rw [map_zero,center,sub_neg_eq_add]
      exact hzero.symm
    · rw [norm_zero]
      positivity
  obtain ⟨regular,he⟩ := threeGridTripleShiftLiftN7 (period (loc v) i) (m^k)
    (η (loc v) i) (shift (loc v) i) (q (loc v) i) (fun s hs => (ker s).mp hs)
    (mb (loc v) i) (mc (loc v) i) z₀ z reg (hz₀.trans hz.symm) t₀ t ht₀ ht
  exact ⟨regular,fun j => (eq j).trans (congrFun he j).symm⟩

#print axioms threeShiftFixedArchLiftN7
end Q484.MixedSlots
