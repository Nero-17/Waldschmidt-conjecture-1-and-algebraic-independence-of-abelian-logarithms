import Q484.MixedSlots.ThreeShiftZeroTorsionN7
import Q484.MixedSlots.ThreeShiftLedgerDiagonalN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.ChartPhysical Q484.Crystal
open NumberField Q484.Local Q484.Smooth Q484.Division Q484.CrystalFull Q484.Mixed Q484.FourierCut
open scoped NumberField PeriodPair Classical
attribute [local instance] jetAdditive

set_option Elab.async true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 3600000 in
set_option autoImplicit false in
theorem threeShiftZeroDiagonalN7 {B V W T : Type} [Fintype B] [Fintype W]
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
      let Trow := fun (g : Multiplicative (Fin d → ZMod (m^k))) (i : B ⊕ Fin 2) =>
        let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
        (((β i).basis (m^k) (NeZero.ne _)).symm (z 0, z 1)).val
      let G := Multiplicative (Fin d → ZMod (m^k))
      let N := m^k
      ∀ {F A : Type} [Field F] [NumberField F] (t : G ≃ A)
        (charges : ↥sample → A → F) (den : Ideal (𝓞 F)) (radii : InfinitePlace F → ℝ)
        {n deg : ℕ} {cost mass scale : ℝ},
      Real.log (n:ℝ) ≤ Real.log ((sample.card.factorial^c : ℕ):ℝ) + cost →
      mass ≤ Real.log (1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1))) +
        Real.log 2 + b + sample.card * H →
      let good := fun a : A => ∀ i, Trow (t.symm a) i ≠ 0 ∧ N • Trow (t.symm a) i = 0
      (den ≠ ⊥ ∧ (∀ u y, good y → IdealClears den (charges u y)) ∧
       (∀ v, 0 ≤ radii v) ∧ (∀ (v : InfinitePlace F) u y, good y →
         ‖v.embedding (charges u y)‖ ≤ Real.exp (radii v)) ∧
       normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) radii =
         Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log (Real.exp (mass+cost)) + deg * Real.log scale) →
      ∀ s : Finset G, s ⊆ sample →
      den ≠ ⊥ ∧ (∀ v, 0 ≤ radii v) ∧
      normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) radii ≤
        3 * Z * Real.log 2 + 2 * cost + deg * Real.log ((12*N^4:ℕ):ℝ) + deg * Real.log scale ∧
      ∀ (v : V) (w : W) (x : G), ∃ kept : Finset G, kept ⊆ s ∧ s.card ≤ kept.card + 2*c ∧
        ∀ i : ↥sample, i.val ∈ kept → x+i.val ∉ exc v ∧ x+i.val ∉ bad w ∧
          (∀ l, Trow (x+i.val) l ≠ 0 ∧ N • Trow (x+i.val) l = 0) ∧
          (∀ e l, place e l (Trow (x+i.val) l) ≠ 0 ∧ N • place e l (Trow (x+i.val) l) = 0) ∧
          IdealClears den (charges i (t (x+i.val))) ∧
          ∀ σ : InfinitePlace F, ‖σ.embedding (charges i (t (x+i.val)))‖ ≤ Real.exp (radii σ) := by
  dsimp
  obtain ⟨δ0,price0,hd0,h10,hp10,h0⟩ := threeShiftZeroTorsionN7 β place hp model j hj integral
    period q Λ disc surj exactness range_eq η shift mark
  refine ⟨δ0,price0,hd0,h10,hp10,?_⟩
  intro m0 k0 d0 inst0 r0 b0 src0
  obtain ⟨δ,price,hd,h1,hp1,h⟩ := threeShiftZeroTorsionN7 β place hp model j hj integral
    period q Λ disc surj exactness range_eq η shift mark
  refine ⟨δ,price,hd,h1,hp1,?_⟩
  intro m k d inst r b src slot C u H hC hu hH
  obtain ⟨radius,hr,hit,hf₀,ha,rest⟩ := h m k d r b src slot C u H hC hu hH
  refine ⟨radius,hr,hit,hf₀,ha,?_⟩
  obtain ⟨out,nz,archRead,lift,cap,sample,card,fees,ne,le,lower,finite,arch,rows⟩ := rest
  refine ⟨out,nz,archRead,lift,cap,sample,card,fees,ne,le,lower,finite,arch,?_⟩
  intro F A fieldF numberF t charges den radii n deg cost mass scale hlog hL ledger s hs
  let D := threeShiftFixedPolesN7 (A:=fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)) (fun _ => {0})
  let L := threeShiftPoleLabelsN7 D
  let excluded := fun v => mkExcludedConcreteN7 (slot:=slot) (proj:=fun l : L => l.1)
    (read:=threeShiftBettiReadN7 β place (m^k)) (hit:=hit) v
  let exc := fun v : V => excluded (Sum.inl v : V ⊕ W)
  let bad := fun w : W => excluded (Sum.inr w : V ⊕ W)
  let T := fun (g : Multiplicative (Fin d → ZMod (m^k))) (i : B ⊕ Fin 2) =>
    let z := threeShiftSlotProjN7 (m:=m) (k:=k) slot i g
    (((β i).basis (m^k) (NeZero.ne _)).symm (z 0, z 1)).val
  let G := Multiplicative (Fin d → ZMod (m^k))
  let N := m^k
  let c := (∑ i : B, (({0} : Finset (WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω))).card)) + 2
  have bare : ∀ (v : V) (w : W) (x : G) (u : Finset G), u ⊆ sample →
      ∃ q : Finset G, q ⊆ u ∧ u.card ≤ q.card + 2*c ∧
        ∀ y ∈ q, x+y ∉ exc v ∧ x+y ∉ bad w ∧
          ∀ l, T (x+y) l ≠ 0 ∧ N • T (x+y) l = 0 := by
    intro v w x u hu
    obtain ⟨q,hq,hc,hrow⟩ := rows v w x u hu
    exact ⟨q,hq,hc,fun y hy => ⟨(hrow y hy).1,(hrow y hy).2.1,(hrow y hy).2.2.1⟩⟩
  obtain ⟨hdn,hrn,hcost,_⟩ := threeShiftLedgerDiagonalN7 (n:=n) (N:=N) (deg:=deg)
    (M:=scale) (exc:=exc) (bad:=bad) t T sample charges den radii fees hlog hL ledger bare hs
  refine ⟨hdn,hrn,hcost,?_⟩
  intro v w x
  obtain ⟨kept,hk,hcard,hrow⟩ := rows v w x s hs
  refine ⟨kept,hk,hcard,?_⟩
  intro i hi
  obtain ⟨he,hb,ht,ha'⟩ := hrow i.val hi
  have hg0 : ∀ l, T (x+i.val) l ≠ 0 ∧ N • T (x+i.val) l = 0 := by
    intro l
    simpa [T,N] using ht l
  have hg := (show (∀ l, T (t.symm (t (x+i.val))) l ≠ 0 ∧
      N • T (t.symm (t (x+i.val))) l = 0) by
    simpa using hg0)
  exact ⟨he,hb,ht,ha',ledger.2.1 i _ hg,fun σ => ledger.2.2.2.1 σ i _ hg⟩


#print axioms threeShiftZeroDiagonalN7
end Q484.MixedSlots
