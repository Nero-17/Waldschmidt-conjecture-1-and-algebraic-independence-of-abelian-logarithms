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

theorem threeShiftFixedArchReadN7 {B V W T : Type} [Fintype B] [Fintype W]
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
  obtain ⟨δ,price,hd,h1,hp1,h⟩ := threeShiftFixedReadN7 β moving origin place hp base
    model j hj integral period q Λ disc surj exactness range_eq η shift mark markB markC hm hf
  refine ⟨δ,price,hd,h1,hp1,?_⟩
  intro m k d inst r b src slot C u H hC hu hH D c L a P
  obtain ⟨radius,hr,hit,hf₀,ha,rest⟩ := h m k d r b src slot C u H hC hu hH
  refine ⟨radius,hr,hit,hf₀,ha,?_⟩
  intro excluded exc bad Z p
  refine ⟨rest.1,rest.2.1,rest.2.2.1,?_,rest.2.2.2⟩
  intro F A fieldF numberF loc row x envelope exception coords cap
  have combined := threeGridArchExceptionalN7 (E := fun w i => E (.inr w) i)
    period q η mb mc
    (fun w i g => threeShiftBettiReadN7 β place (m^k) (.inr w) i (threeShiftSlotProjN7 slot i g))
    bad (m^k) price rest.2.1 loc row x envelope exception coords
  have hn : 1 ≤ ((m^k : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (m^k))
  have hprice : 1 ≤ price * (((m^k : ℕ) : ℝ)^3) :=
    one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hn)
  have good (v : InfinitePlace F) (y : A) (hy : row v y ∉ bad (loc v)) (e : (B ⊕ Fin 2) × Fin 3) :
      ‖v.embedding (x y e)‖ ≤ price * (((m^k : ℕ) : ℝ)^3) := by
    simpa only [if_neg hy,max_eq_right hprice] using combined.2 v y e
  refine ⟨?_,?_,good,?_⟩
  · intro y v
    by_cases hy : row v y ∈ bad (loc v)
    · simpa only [cap,if_pos hy] using (exception v y hy).1
    · simpa only [cap,if_neg hy,max_eq_right hprice] using hprice
  · intro v y e
    by_cases hy : row v y ∈ bad (loc v)
    · simpa only [cap,if_pos hy] using (exception v y hy).2 e
    · simpa only [cap,if_neg hy,max_eq_right hprice] using good v y hy e
  intro v y e
  by_cases hy : row v y ∈ bad (loc v)
  · exact ((exception v y hy).2 e).trans (le_max_left _ _)
  · exact (good v y hy e).trans (le_max_right _ _)

#print axioms threeShiftFixedArchReadN7
end Q484.MixedSlots
