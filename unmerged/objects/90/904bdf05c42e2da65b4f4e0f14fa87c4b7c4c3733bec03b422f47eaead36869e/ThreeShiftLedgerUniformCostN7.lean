import Q484.MixedSlots.ThreeShiftLedgerActualN7
import Q484.MixedSlots.ThreeShiftFixedUniformN7
import Q484.MixedSlots.ThreeShiftFixedRowN7
import Q484.MixedSlots.ThreeShiftFixedCostN7
import Q484.MixedSlots.ThreeShiftSubFeesN7
import Q484.CrystalFull.DescendThreeLedgerN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal.NeroFirstCopy
open Q484.Mixed Q484.FourierCut Q484.MixedSlots Q484.JointCrystal WeierstrassCurve.Affine
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.Height Q484.Crystal
open scoped NumberField PeriodPair Classical
attribute [local instance] jetAdditive
set_option maxHeartbeats 10000000 in
theorem threeShiftLedgerUniformCostN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (V₁ : ι → WeierstrassCurve F)
    (input : ∀ i (σ : F →+* ℂ), ∃ L, SignedPointPeriod ((V₁ i).map σ) L)
    (hw : ∀ i, IsIntegral ℤ (V₁ i).a₁ ∧ IsIntegral ℤ (V₁ i).a₂ ∧ IsIntegral ℤ (V₁ i).a₃ ∧
      IsIntegral ℤ (V₁ i).a₄ ∧ IsIntegral ℤ (V₁ i).a₆) (c₁ : ι → σ) (P₁ W₁ : σ → Polynomial F) (u₁ : F) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ d₁ r₁ k₁ : ℕ, ∃ R : ℝ, 0 < d₁ ∧ 0 < r₁ ∧ 0 ≤ R ∧
    ∀ {B V W T : Type} [Fintype B] [Fintype W]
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
    (hf : ∀ w i, base (.inr w) (.inr i) = 0),
    let mb : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markB w i mark) (fun _ => 0)
    let mc : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markC w i mark) (fun _ => 0)
    ∃ δ price : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ price ∧
    ∀ (m k d : ℕ) [NeZero (m^k)] (r b : ℝ),
    sourceLocalAt m k d ((∑ i, (moving i).card) + 2) r b →
    ∀ (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d) (C u H : ℝ),
    0 ≤ C → C + 193 ≤ u → 0 ≤ H → H ≤ (m:ℝ)*r^C →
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
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ (l : V) (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ (l : W) (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      let b₀ := b
      let H₀ := H
      ∀ (D H : ℕ),
      let b := sample.card.factorial^c
      let n := r₁^(D+H*k₁)*(H.factorial*d₁^H*b)
      let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+R*((D:ℝ)+H)
      0 < n ∧ Real.log n ≤ Real.log b + cost ∧
      ∀ {K A : Type} [Field K] [NumberField K] [Algebra F K]
        (f : ↥sample → MvPolynomial (ι × Fin 3) K), (∀ s, (f s).totalDegree ≤ D) →
        (∀ s, MvPolynomial.C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
        ∀ (L : ℝ), 0 ≤ L →
        L ≤ Real.log (1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1))) +
          Real.log 2 + b₀ + sample.card * H₀ →
        (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ L) →
        ∀ [DecidableEq K] (N : ℕ) [NeZero N],
        let E := fun i => (V₁ i).baseChange K
        ∀ {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
          [DecidableEq Ω] [Algebra Ω ℂ] [Normal F K] [IsGalois K Ω] {d₀ : ℕ}
          (betti : ∀ i, Q484.JointCrystal.CurveBetti (V₁ i).toAffine Ω) (slot : ι → Fin 2 ↪ Fin d₀)
          (U : (K ≃ₐ[F] K) →* (Matrix (Fin d₀) (Fin d₀) (ZMod N))ˣ),
          (∀ (g : Ω ≃ₐ[F] Ω) i, (U (g.restrictNormal K)).val.submatrix (slot i) (slot i) =
            (betti i).finiteMatrix N (NeZero.ne N) g) →
        let curves := fun i => (V₁ i).toAffine
        ∀     (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((curves i).baseChange Ω))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    (t : Multiplicative (Fin d₀ → ZMod N) ≃ A)
    (regular : (Fin d₀ → Fin N) → Prop)
    (preserve : ∀ γ : K ≃ₐ[F] K, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (coords : (Fin d₀ → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (model : ∀ (φ : K →+* ℂ) (γ : K ≃ₐ[F] K),
      (∀ seen, algebraMap Ω ℂ (algebraMap K Ω (γ seen)) = φ seen) →
      ∀ y, good y → ∀ i,
      let W₁ := ((curves i).baseChange Ω).baseChange ℂ
      ∃ (g : Ω ≃ₐ[F] Ω) (z : Point ((curves i).baseChange Ω) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ seen, algebraMap Ω ℂ (g (algebraMap K Ω seen)) = φ seen) ∧
      (∀ u₁ ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u₁+v.val) = tracePeriodZeta (pp i) u₁ + η v) ∧
      (∀ P₁ Q, z P₁ + z Q - z (P₁+Q) ∈ (pp i).lattice) ∧
      (∀ P₁, P₁ ≠ 0 → z P₁ ∉ (pp i).lattice) ∧
      (∀ P₁, P₁ ≠ 0 → ℘[pp i] (z P₁) = affineCoords W₁.toAffine (threeGridTorsionMap (curves i) g P₁) false + W₁.b₂/12 ∧
        ℘'[pp i] (z P₁) = 2*affineCoords W₁.toAffine (threeGridTorsionMap (curves i) g P₁) true +
          W₁.a₁*affineCoords W₁.toAffine (threeGridTorsionMap (curves i) g P₁) false + W₁.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    [Algebra F ℂ] (embed : K →ₐ[F] ℂ)
    (hσ : ∀ a, embed a = algebraMap Ω ℂ (algebraMap K Ω a))
    (values : A → ι × Fin 3 → K) (seen : (Fin d₀ → Fin N) → ι × Fin 3 → ℂ)
    (hc : ∀ x, regular x → seen x = coords x)
    (read : ∀ φ : K →ₐ[F] ℂ, ∀ γ : K ≃ₐ[F] K, (∀ z, embed (γ z) = φ z) →
        ∀ y i, φ (values y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i)
    (sec : ∀ i, ∀ u₁ ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u₁ ≠ ℘[pp i] w →
      ℘[pp i] (u₁+w) = ((℘'[pp i] u₁-℘'[pp i] w)/(2*(℘[pp i] u₁-℘[pp i] w)))^2 - ℘[pp i] u₁ - ℘[pp i] w),
        let M := 2*(C₀*N)^3
        let Q := fun s => jetManyTransport c₁ (fun t => (P₁ t).map (algebraMap F K)) (fun t => (W₁ t).map (algebraMap F K)) (f s) (algebraMap F K u₁) H
        let charges := fun s y => eval (values y) (Q s)
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r₁ := fun _ : InfinitePlace K => Real.log (B*M^deg)
    den ≠ ⊥ ∧ (∀ u₁ y, good y → IdealClears den (charges u₁ y)) ∧
    (∀ v, 0 ≤ r₁ v) ∧ (∀ (v : InfinitePlace K) u₁ y, good y → ‖v.embedding (charges u₁ y)‖ ≤ Real.exp (r₁ v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r₁ =
      Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + deg * Real.log M ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r₁ ≤
      3 * Z * Real.log 2 + 2 * cost + deg * Real.log ((12*N^4:ℕ):ℝ) + deg * Real.log M ∧
    ∀ (v : V) (w : W) (x : Multiplicative (Fin d → ZMod (m^k))) (s : Finset _), s ⊆ sample →
      ∃ kept : Finset _, kept ⊆ s ∧ s.card ≤ kept.card + 2*c ∧
        (∀ y ∈ kept, x+y ∉ exc v ∧ x+y ∉ bad w) ∧
        (∀ i : ↥sample, i.val ∈ kept → ∀ y, good y → IdealClears den (charges i y)) ∧
        (∀ (φ : InfinitePlace K) (i : ↥sample), i.val ∈ kept → ∀ y, good y →
          ‖φ.embedding (charges i y)‖ ≤ Real.exp (r₁ φ)) := by
  obtain ⟨C₀,hC₀,d₁,r₁,k₁,R,hd₁,hr₁,hR,flow⟩ :=
    threeShiftLedgerActualN7 V₁ input hw c₁ P₁ W₁ u₁
  refine ⟨C₀,hC₀,d₁,r₁,k₁,R,hd₁,hr₁,hR,?_⟩
  intro B V W T _ _ K₀ Ω₀ _ _ _ _ _ curve β moving origin E₀ _ place hp base M₀ _ _ _ _
  intro model₀ j hj integral period q Λ disc surj exactness range_eq η shift mark markB markC hm hf
  intro mb mc
  obtain ⟨δ,price,hd,h1,hp1,run⟩ := threeShiftFixedUniformN7 β moving origin place hp base
    model₀ j hj integral period q Λ disc surj exactness range_eq η shift mark markB markC hm hf
  refine ⟨δ,price,hd,h1,hp1,?_⟩
  intro m k d inst r b₀' src slot₀ C u H₀' hC hu hheight hH D₀ c L₀ a P
  obtain ⟨radius,hr,hit,hf₀,ha,rest⟩ := run m k d r b₀' src slot₀ C u H₀' hC hu hH
  refine ⟨radius,hr,hit,hf₀,ha,?_⟩
  intro excluded exc bad Z p
  obtain ⟨out,arch,sample,card,fees,ne,le,lower,finite,inf⟩ := rest
  refine ⟨out,arch,sample,card,fees,ne,le,lower,finite,inf,?_⟩
  intro b₀ H₀ D H b n cost
  obtain ⟨hn,hlog,hall⟩ := flow sample hheight fees sample (fun _ hy => hy) D H
  refine ⟨hn,hlog,?_⟩
  intro K A _ _ _ f hdeg hi L hL mass hmass _ N _ E Ω _ _ _ _ _ _ _ _ d₀ betti slot U hU
  intro curves good T' ht nt t regular preserve coords pp model _ embed he values seen hc read sec
  intro M Q charges B' deg den radii
  obtain ⟨hne,clearRows,hpos,hbound,ledger,total⟩ :=
    hall (A:=A) f hdeg hi L hL mass hmass N betti slot U hU good T' ht nt t regular
      preserve coords pp model embed he values seen hc read sec
  refine ⟨hne,clearRows,hpos,hbound,ledger,total,?_⟩
  intro v w x s hs
  obtain ⟨kept,hsub,hcard,hboth⟩ := threeShiftFixedRowN7
    (bound := fun v g l => P v l g ≠ 0) (fun v g hg l => (out v g hg l).1) finite inf v w x hs
  exact ⟨kept,hsub,hcard,fun y hy => ⟨(hboth y hy).1,(hboth y hy).2.1⟩,
    fun i _ y hy => clearRows i y hy, fun φ i _ y hy => hbound φ i y hy⟩

#print axioms threeShiftLedgerUniformCostN7
end Q484.MixedSlots
