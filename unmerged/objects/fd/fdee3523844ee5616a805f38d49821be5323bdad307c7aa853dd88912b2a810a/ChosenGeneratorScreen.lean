import Q484.HeightFull.ChosenGeneratorDeleteAll
open Q484.Upper
open Filter
namespace Q484.HeightGrid
open Q484.Crystal Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main
open Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]
set_option maxHeartbeats 2000000
theorem chosenGeneratorScreen [∀ i, IsEmpty (K i)] (e : Fin d ≃ Col I (PairIndex I)) (n : ℕ) (hpos : 0 < n)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (E : EllipticChart K) (simple : ∀ z, E.S z = 0 → deriv E.S z ≠ 0)
    (zeros : ∀ z, E.S z = 0 → ∃ k, z = FW.period P k)
    {p v : ℕ} (hd : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ {F B A : Type} [Field F] [AddCommGroup B] [AddCommGroup A]
      (β : killedBy (m^k) B ≃+ ZMod (m^k) × ZMod (m^k)) (coord : B → Fin 3 → F)
      (root : ZMod (m^k) ≃+ killedBy (m^k) (Additive Fˣ))
      (β' : killedBy (m^k) B ≃+ ZMod (m^k) × ZMod (m^k))
    (root' : ZMod (m^k) ≃+ killedBy (m^k) (Additive Fˣ))
    (σ : F →+* ℂ)
    (hr : σ ((root' 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / ((m^k:ℕ):ℂ)))
    (hn : n.Coprime (m^k)) (hn' : σ (n:F) ≠ 0)
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod (m^k)),(v.2 : ZMod (m^k)))).val =
      expE (Ω ((v.1:ℂ)/((m^k:ℕ):ℂ),(v.2:ℂ)/((m^k:ℕ):ℂ))))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    (T : CoordinateAut (Col I (PairIndex I)) (m^k))
    (hc : ∀ v z t, v ≠ 0 → expE (z,t) = ι v →
      E.S z ≠ 0 ∧ ∀ r : Fin 3, σ (coord v r) = ![t - E.ζ z, E.X z, E.Y z] r),
    let perm := orbitGridPerm e T
    let D := T.trans (chosenBasisChange β β' (root.trans root'.symm))
    let act := D.trans (chosenGridScale I n hn).symm
    let point := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F))
    let b := chosenGeneratorChart E e σ (n:F) hn' Ω U hτ
    ∃ (chart excluded : Finset (Multiplicative (Fin d → ZMod (m^k)))) (region : Set (Fin d → ℝ)) (η δ W : ℝ),
      chart.card * (m^k)^2 ≤ (Fintype.card I+4)*Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      chart.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      (∀ y ∉ chart, ∀ i, chosenGeneratorBase β ((perm y).toAdd ∘ e.symm) i ≠ 0) ∧
      excluded.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      (∀ x ∉ excluded, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) regionᶜ) ∧
      (∀ x ∈ region, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ 1 ≤ W ∧ W ≤ max ((m:ℝ)^p) C ∧
      generatorBalls b region η ((smoothR m)^v)⁻¹ W ∧
      ∀ y ∉ chart, let u := act (y.toAdd ∘ e.symm)
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (u ∘ e))) regionᶜ →
        let x := fun j => (Q484.FourierCut.gridPoint (residuePoint (u ∘ e)) j : ℂ)
        (∀ j, σ (point (perm y) j) = b x j) ∧
        ∀ i, E.S (chosenArguments e (σ (n:F)) hn' Ω U.det hτ x (chosenAxis i 0)) ≠ 0 := by
  obtain ⟨C,hC,hgrid⟩ := chosenGeneratorModelGrid e n hpos Ω U hτ hdet P ha hb E simple zeros hd hp hv
  refine ⟨C,hC,?_⟩
  filter_upwards [hgrid,chosenGeneratorDeleteAll e] with m hm hdels
  intro k hk nz F B A _ _ _ β coord root β' root' σ hr hn hn' expE ι period L _ _ _ T hc
    perm D act point b
  obtain ⟨chart,ht,hcard,hnz⟩ := hdels k hk β perm
  obtain ⟨excluded,R,η,δ,W,h⟩ :=
    hm k hk β coord root β' root' σ hr hn hn' expE ι period L T chart hc hnz
  exact ⟨chart,excluded,R,η,δ,W,ht,hcard,hnz,h⟩
#print axioms chosenGeneratorScreen
end
end Q484.HeightGrid
