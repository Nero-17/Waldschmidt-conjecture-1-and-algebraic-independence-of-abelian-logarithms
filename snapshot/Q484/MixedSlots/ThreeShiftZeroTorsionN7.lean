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

noncomputable def mkExcludedConcreteN7 {A V W L : Type} {m k d : ℕ} [NeZero (m^k)]
    {E : (V ⊕ W) → A → Type} [∀ v i, AddCommGroup (E v i)]
    (slot : A → Fin 2 ↪ Fin d) (proj : L → A)
    (read : ∀ v i, (Fin 2 → ZMod (m^k)) →+ E v i)
    (hit : ∀ v l, E v (proj l) → Prop) (v : V ⊕ W) : Finset (Multiplicative (Fin d → ZMod (m^k))) := by
  classical
  exact Finset.univ.filter (fun y => ∃ l : L, hit v l (read v (proj l) (threeShiftSlotProjN7 slot (proj l) y)))

noncomputable def filterCardLeN7 {α : Type} (sample : Finset α) (pred : α → Prop) (c : ℕ) : Prop := by
  classical
  exact (sample.filter pred).card ≤ c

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
    let moving := fun i : B => ({0} : Finset (WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω)))
    let base : ∀ (v : V ⊕ W) (i : B ⊕ Fin 2), E v i := fun _ _ => 0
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
    ∃ radius : V → ℝ, (∀ v : V, ‖((m^k:ℕ):M v)‖/2 ≤ radius v ∧ radius v < ‖((m^k:ℕ):M v)‖) ∧

      ∃ hit : ∀ v : V ⊕ W, ∀ l : L, E v l.1 → Prop,
        (∀ (v : V) (l : L) (y : E (.inl v) l.1), hit (.inl v) l y ↔ threeShiftLongDiskN7 (model v l.1) (radius v) (j v l.1 (y - a (.inl v) l))) ∧
        (∀ (w : W) (l : L) (y : E (.inr w) l.1), hit (.inr w) l y ↔ ∃ u : ℂ, q w l.1 u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ / (3 * (m^k : ℕ))) ∧
    let excluded := fun v => mkExcludedConcreteN7 (slot:=slot) (proj:=fun l : L => l.1)
      (read:=threeShiftBettiReadN7 β place (m^k)) (hit:=hit) v
    let exc := fun v : V => excluded (Sum.inl v : V ⊕ W)
    let bad := fun w : W => excluded (Sum.inr w : V ⊕ W)
    let Z : ℝ := ((m:ℝ) * Real.rpow r u) / (4:ℝ)
    let p : ℕ := ⌈r ^ (31 : ℕ)⌉₊
    (∀ v : V, ∀ g : Multiplicative (Fin d → ZMod (m^k)), g ∉ exc v → ∀ l : L, P v l g ≠ 0 ∧
      ‖(((m^k : ℕ) : M v) ^ (2 : ℕ)) * Q484.Crystal.affineCoords (model v l.1) (P v l g) false‖ ≤ (1 : ℝ) ∧
      ‖(((m^k : ℕ) : M v) ^ (3 : ℕ)) * Q484.Crystal.affineCoords (model v l.1) (P v l g) true‖ ≤ (1 : ℝ)) ∧
    (∀ w : W, ∀ g : Multiplicative (Fin d → ZMod (m^k)), g ∉ bad w → ∀ i,
      threeShiftBettiReadN7 β place (m^k) (.inr w) i (threeShiftSlotProjN7 slot i g) ≠ 0) ∧
    (∀ w : W, ∀ g : Multiplicative (Fin d → ZMod (m^k)), g ∉ bad w → ∀ i, ∀ z : ℂ,
      q w i z = threeShiftBettiReadN7 β place (m^k) (.inr w) i (threeShiftSlotProjN7 slot i g) →
      ∀ v : (period w i).lattice.toAddSubgroup, v.val = (m^k : ℕ) • z →
      ∀ j : Fin 3, ‖(![η w i v / ((m^k : ℕ) : ℂ) - tracePeriodZeta (period w i) z,
        ℘[period w i] z, ℘'[period w i] z] : Fin 3 → ℂ) j‖ ≤
        price * (((m^k : ℕ) : ℝ) ^ (3 : ℕ))) ∧
    (∀ w : W, ∀ g : Multiplicative (Fin d → ZMod (m^k)), g ∉ bad w → ∀ i,
      ∃ z : ℂ, ∃ v : (period w i).lattice.toAddSubgroup,
      q w i z = threeShiftBettiReadN7 β place (m^k) (.inr w) i (threeShiftSlotProjN7 slot i g) ∧
      v.val = (m^k : ℕ) • z ∧
      let triple : Fin 3 → ℂ := ![η w i v / ((m^k : ℕ) : ℂ) - tracePeriodZeta (period w i) z,
        ℘[period w i] z, ℘'[period w i] z]
      (∀ j, ‖triple j‖ ≤ price * (((m^k : ℕ) : ℝ) ^ (3 : ℕ))) ∧
      ∀ (φ : Ω →+* ℂ) (value : Fin 3 → Ω), (∀ j : Fin 3, φ (value j) = triple j) →
        ∀ j : Fin 3, ‖φ (value j)‖ ≤ price * (((m^k : ℕ) : ℝ) ^ (3 : ℕ))) ∧
    (∀ (F A : Type) [Field F] [NumberField F]
      (loc : InfinitePlace F → W)
      (row : InfinitePlace F → A → Multiplicative (Fin d → ZMod (m^k)))
      (x : A → (B ⊕ Fin 2) × Fin 3 → F) (envelope : A → InfinitePlace F → ℝ),
      (∀ (v : InfinitePlace F) (y : A), row v y ∈ bad (loc v) →
        1 ≤ envelope y v ∧ ∀ (a : (B ⊕ Fin 2) × Fin 3), ‖v.embedding (x y a)‖ ≤ envelope y v) →
      (∀ (v : InfinitePlace F) (y : A), row v y ∉ bad (loc v) → ∀ i,
        ∃ z : ℂ, q (loc v) i z = threeShiftBettiReadN7 β place (m^k) (.inr (loc v)) i
          (threeShiftSlotProjN7 slot i (row v y)) ∧
        ∃ t : (period (loc v) i).lattice.toAddSubgroup, t.val = (m^k : ℕ) • z ∧
        ∀ j : Fin 3, v.embedding (x y (i, (![2,0,1] : Fin 3 → Fin 3) j)) =
          (![η (loc v) i t/(m^k : ℕ) -
            tracePeriodZeta (period (loc v) i) z,
            ℘[period (loc v) i] z,
            ℘'[period (loc v) i] z] : Fin 3 → ℂ) j) →
      (∀ (v : InfinitePlace F) (y : A), row v y ∉ bad (loc v) → ∀ i,
        ∀ z : ℂ, q (loc v) i z = threeShiftBettiReadN7 β place (m^k) (.inr (loc v)) i
          (threeShiftSlotProjN7 slot i (row v y)) →
        ∀ t : (period (loc v) i).lattice.toAddSubgroup, t.val = (m^k : ℕ) • z →
        z ∉ (period (loc v) i).lattice ∧
        ∀ j : Fin 3, v.embedding (x y (i, (![2,0,1] : Fin 3 → Fin 3) j)) =
          (![η (loc v) i t/(m^k : ℕ) -
            tracePeriodZeta (period (loc v) i) z,
            ℘[period (loc v) i] z,
            ℘'[period (loc v) i] z] : Fin 3 → ℂ) j) ∧
      let cap := fun y v => if row v y ∈ bad (loc v) then envelope y v
        else max 1 (price * (((m^k : ℕ) : ℝ) ^ (3 : ℕ)))
      (∀ (y : A) (v : InfinitePlace F), 1 ≤ cap y v) ∧
      (∀ (v : InfinitePlace F) (y : A) (a : (B ⊕ Fin 2) × Fin 3), ‖v.embedding (x y a)‖ ≤ cap y v) ∧
      (∀ (v : InfinitePlace F) (y : A), row v y ∉ bad (loc v) → ∀ (a : (B ⊕ Fin 2) × Fin 3),
        ‖v.embedding (x y a)‖ ≤ price * (((m^k : ℕ) : ℝ) ^ (3 : ℕ))) ∧
      (∀ (v : InfinitePlace F) (y : A) (a : (B ⊕ Fin 2) × Fin 3), ‖v.embedding (x y a)‖ ≤
        max (envelope y v) (price * (((m^k : ℕ) : ℝ) ^ (3 : ℕ))))) ∧
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p ^ (2 : ℕ) ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p ^ (2 : ℕ) ≤ sample.card ∧ r ^ (31 : ℕ) ≤ (p : ℝ) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), filterCardLeN7 sample (fun y => x+y ∈ exc l) c) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), filterCardLeN7 sample (fun y => x+y ∈ bad l) c) ∧
      threeShiftZeroRetainedRowsN7 β place m k d slot sample exc bad c := by
  dsimp
  have harch := threeShiftZeroArchN7 β place hp model j hj integral period q Λ disc surj exactness range_eq η shift mark
  dsimp [threeShiftZeroArchN7, threeShiftFixedArchLiftN7] at harch
  rcases harch with ⟨δ,price,hd,h1,hp1,h⟩
  refine ⟨δ,price,hd,h1,hp1,?_⟩
  intro m k d inst r b src slot C u H hC hu hH
  obtain ⟨radius,hr,hit,hf₀,ha,rest⟩ := h m k d r b src slot C u H hC hu hH
  refine ⟨radius,hr,hit,hf₀,ha,?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v g hg l
    apply rest.1 v g ?_ l
    intro hmem
    apply hg
    classical
    simpa [mkExcludedConcreteN7] using hmem
  · intro w g hg i
    have hzero := threeShiftZeroBareN7
      (place := fun i => place (.inr w) i)
      (q := q w)
      (read := fun i g => threeShiftBettiReadN7 β place (m^k) (.inr w) i
        (threeShiftSlotProjN7 slot i g))
      (N := m^k) (δ := δ) hd
      (fun l y => hit (.inr w) l y) (fun l y => ha w l y) g
      ?_
    · exact hzero i
    · intro hmem
      apply hg
      classical
      simpa [mkExcludedConcreteN7] using hmem
  · intro w g hg i z hz v hv j
    have hh := rest.2.1 w g ?_ i z hz v hv j
    · simpa using hh
    · intro hmem
      apply hg
      classical
      simpa [mkExcludedConcreteN7] using hmem
  · intro w g hg i
    have hres := rest.2.2.1 w g (by
      intro hmem
      apply hg
      classical
      simpa [mkExcludedConcreteN7] using hmem) i
    obtain ⟨z,v,hq,hv,htriple,hφ⟩ := hres
    refine ⟨z,v,hq,hv,?_,?_⟩
    · simpa using htriple
    · intro φ value heq j
      apply hφ φ value ?_ j
      intro j'
      simpa using heq j'
  · intro F A fieldF numberF loc row x envelope exception coords
    have hrest := rest.2.2.2.1 F A loc row x envelope
      (by
        intro v y hy
        apply exception v y
        classical
        simpa [mkExcludedConcreteN7] using hy)
      (by
        intro v y hy i
        simpa using coords v y (by
          intro hmem
          apply hy
          classical
          simpa [mkExcludedConcreteN7] using hmem) i)
    simpa [mkExcludedConcreteN7] using hrest
  · obtain ⟨sample, card, fees, ne, lower, pbound, filter1, filter2⟩ := rest.2.2.2.2
    refine ⟨sample, card, fees, ne, lower, pbound, ?_, ?_, ?_⟩
    · simpa [filterCardLeN7, mkExcludedConcreteN7] using filter1
    · simpa [filterCardLeN7, mkExcludedConcreteN7] using filter2
    · unfold threeShiftZeroRetainedRowsN7
      intro pointAt v w x s hs
      let D := threeShiftFixedPolesN7 (A := fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)) (fun _ => {0})
      let L := threeShiftPoleLabelsN7 D
      let a := threeShiftPoleCenterN7 D place (fun _ _ => 0)
      let P := fun (v : V) (l : L) (g : Multiplicative (Fin d → ZMod (m^k))) =>
        j v l.1 (threeShiftBettiReadN7 β place (m^k) (.inl v) l.1
          (threeShiftSlotProjN7 slot l.1 g) - a (.inl v) l)
      let exc : V → Finset (Multiplicative (Fin d → ZMod (m^k))) :=
        fun v => mkExcludedConcreteN7 slot (fun l : L => l.1)
          (threeShiftBettiReadN7 β place (m^k)) hit (.inl v)
      let bad : W → Finset (Multiplicative (Fin d → ZMod (m^k))) :=
        fun w => mkExcludedConcreteN7 slot (fun l : L => l.1)
          (threeShiftBettiReadN7 β place (m^k)) hit (.inr w)
      have mem_exc (v : V) (g : Multiplicative (Fin d → ZMod (m^k))) :
          g ∈ exc v ↔ ∃ l : L, hit (.inl v) l
            ((threeShiftBettiReadN7 β place (m^k) (.inl v) l.1)
              ((threeShiftSlotProjN7 slot l.1) g)) := by
        classical
        simp [exc, mkExcludedConcreteN7]
      have mem_bad (w : W) (g : Multiplicative (Fin d → ZMod (m^k))) :
          g ∈ bad w ↔ ∃ l : L, hit (.inr w) l
            ((threeShiftBettiReadN7 β place (m^k) (.inr w) l.1)
              ((threeShiftSlotProjN7 slot l.1) g)) := by
        classical
        simp [bad, mkExcludedConcreteN7]
      have filter_exc (v : V) (x : Multiplicative (Fin d → ZMod (m^k))) :
          sample.filter (fun y => x + y ∈ exc v) =
          {y ∈ sample | x + y ∈ {y |
            ∃ l : L, hit (.inl v) l
              ((threeShiftBettiReadN7 β place (m^k) (.inl v) l.1)
                ((threeShiftSlotProjN7 slot l.1) y))}} := by
        apply Finset.filter_congr
        intro y hy
        rw [mem_exc v (x + y)]
        rfl
      have filter_bad (w : W) (x : Multiplicative (Fin d → ZMod (m^k))) :
          sample.filter (fun y => x + y ∈ bad w) =
          {y ∈ sample | x + y ∈ {y |
            ∃ l : L, hit (.inr w) l
              ((threeShiftBettiReadN7 β place (m^k) (.inr w) l.1)
                ((threeShiftSlotProjN7 slot l.1) y))}} := by
        apply Finset.filter_congr
        intro y hy
        rw [mem_bad w (x + y)]
        rfl
      let c : ℕ := (∑ i : B,
        ({0} : Finset (WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω))).card) + 2
      have outside : ∀ v g, g ∉ exc v → ∀ l : L, P v l g ≠ 0 := by
        intro v g hg l
        have hgood := rest.1 v g (by
          intro hmem
          apply hg
          have hmem' : ∃ l : L, hit (.inl v) l
              ((threeShiftBettiReadN7 β place (m^k) (.inl v) l.1)
                ((threeShiftSlotProjN7 slot l.1) g)) := by
            simpa [L, Set.mem_setOf_eq] using hmem
          rw [mem_exc v g]
          exact hmem') l
        simpa [P, D, L, a] using hgood.1
      have nz : ∀ w g, g ∉ bad w → ∀ i,
          (threeShiftBettiReadN7 β place (m^k) (.inr w) i)
            ((threeShiftSlotProjN7 slot i) g) ≠ 0 := by
        intro w g hg i
        have hzero := threeShiftZeroBareN7
          (place := fun i => place (.inr w) i)
          (q := q w)
          (read := fun i g => threeShiftBettiReadN7 β place (m^k) (.inr w) i
            (threeShiftSlotProjN7 slot i g))
          (N := m^k) (δ := δ) hd
          (fun l y => hit (.inr w) l y) (fun l y => ha w l y) g
          (by
            intro hmem
            apply hg
            have hmem' : ∃ l : L, hit (.inr w) l
                ((threeShiftBettiReadN7 β place (m^k) (.inr w) l.1)
                  ((threeShiftSlotProjN7 slot l.1) g)) := by
              simpa [L, Set.mem_setOf_eq] using hmem
            rw [mem_bad w g]
            exact hmem')
        exact hzero i
      classical
      obtain ⟨t,ht⟩ := threeShiftFixedRowN7
        (exc := exc) (bad := bad) (c := c)
        (bound := fun v g (l : L) => P v l g ≠ 0)
        outside
        (by
          intro l x
          calc
            (sample.filter (fun y => x + y ∈ exc l)).card =
                ({y ∈ sample | x + y ∈ {y |
                  ∃ l' : L, hit (.inl l) l'
                    ((threeShiftBettiReadN7 β place (m^k) (.inl l) l'.1)
                      ((threeShiftSlotProjN7 slot l'.1) y))}}).card := by
              exact congrArg Finset.card (filter_exc l x)
            _ ≤ c := by
              have f1 := filter1 l x
              rw [Finset.filter_congr_decidable] at f1
              simpa [L, c, Set.mem_setOf_eq] using f1)
        (by
          intro l x
          calc
            (sample.filter (fun y => x + y ∈ bad l)).card =
                ({y ∈ sample | x + y ∈ {y |
                  ∃ l' : L, hit (.inr l) l'
                    ((threeShiftBettiReadN7 β place (m^k) (.inr l) l'.1)
                      ((threeShiftSlotProjN7 slot l'.1) y))}}).card := by
              exact congrArg Finset.card (filter_bad l x)
            _ ≤ c := by
              have f2 := filter2 l x
              rw [Finset.filter_congr_decidable] at f2
              simpa [L, c, Set.mem_setOf_eq] using f2)
        v w x hs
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
