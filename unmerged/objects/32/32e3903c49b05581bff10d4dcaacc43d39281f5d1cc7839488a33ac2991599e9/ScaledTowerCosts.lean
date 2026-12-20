import Q484.QuantFull.TowerScaleBound
open Q484.Scales
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Geometry Q484.QuantTheta Q484.Readout Q484.Main Q484.Local Q484.CompareFull NumberField Q484.Smooth
set_option maxHeartbeats 4000000
variable {n dim l N m : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K F S : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
local notation "W" => FullGrid (Fin n ⊕ T) N


open Q484.ReceivingFull Q484.Division Q484.Spread Q484.PositiveSection Q484.ChartPhysical MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}

open Q484.General IsDedekindDomain
open scoped NumberField Fin.CommRing

theorem scaledTowerCosts [Fintype S] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (C : RegularChart E.total base ρ)
    (Q : vectorPoints E T F) (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
 (freq : S → BoundedFrequency l m)
    (q : S → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (R₀ : E.points × Additive (T → Kˣ)) (hQ : N • Q = vectorMarked E T R₀)
    (χ : S → T → ℤ) (weights : S → Fin l → ℤ)
    {Htor : ℝ}
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ (Fintype.card T:ℝ)*m)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ (m:ℝ))
    (f₀ : FinitePlace F → ℝ) (a₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ v, 0 ≤ f₀ v) (ha₀ : ∀ v, 0 ≤ a₀ v) (hcost : ∀ v, coefficientCost v f₀ a₀ ≤ Htor)
    (count d₀ w b : ℕ) (G cost recvHeight : ℝ)
    (sample : Finset W) (hs : sample.Nonempty) (hcard : sample.card = ⌈smoothR m^31⌉₊^2)
    (hpos' : 0 ≤ recvHeight)
    (scale : towerScaleBound ρ dim l b d₀ w (Fintype.card T) count m G Htor cost)
    (hball : ballThreshold F ≤ (m:ℝ)*(smoothR m)^w)
    (hrx : recvHeight ≤ (m:ℝ)*(smoothR m)^w)
    (ha₀' : ∀ v, a₀ v ≤ (smoothR m)^w) :
    let R := smoothR m
    let J := jetOrder m
    let d := ⌊(m:ℝ)*R^(d₀+3)⌋₊
    let H₀ := 2*((m:ℝ)*R^(d₀+3))
    let x := (vectorMarked (L := F) E T R₀).2.toMul
    (∀ (v : FinitePlace F) t, v (x t : F) ≤ Real.exp (f₀ v) ∧ v ((x t : F)⁻¹) ≤ Real.exp (f₀ v)) →
    (∀ (v : InfinitePlace F) t, ‖v.embedding (x t : F)‖ ≤ Real.exp (a₀ v) ∧
      ‖v.embedding ((x t : F)⁻¹)‖ ≤ Real.exp (a₀ v)) →
    letI := (sectionConstants C).toAlgebra
    let h := mixedDirectionIndex e ιe
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let Z := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    ∀ (B₀ B G₁ : ℝ) (H₁ : FinitePlace F → ℝ),
    0 ≤ B₀ → B₀ ≤ R^w → B ≤ R^w → 0 ≤ G₁ → G₁ ≤ R^w →
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (Z t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H₀ →
    jointEnvelope (K := F) (fun z => ∃ t j a, (Z t j).coeff a = z) G →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple e C label Q y i = z) B₀) →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp H₀) →
    (∀ (φ : F →+* ℂ) t j m, ‖φ ((Z t j).coeff m)‖ ≤ Real.exp G) →
    0 ≤ G → 0 ≤ B →
    (∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C (if b then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp B) →
    (∀ v, 0 ≤ H₁ v) → (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) →
    (∀ (v : FinitePlace F) (s : Bool) z, ok (s,v) z →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (H₁ v)) →
    (∀ s, coefficientCost s H₁ (fun _ => 0) ≤ G₁) →
    let a := fun u (y : W) => letterCoeff (q u) (mixedCoordinates e h C (fun i => D i)
      ((y.1.val : F) / N) (fun j => (gridBlock Q label y (j.map e)).1))
    let bad := fun v : FinitePlace F => markedBad (T := T) (fun t => ok (t,v))
    let bad' := fun v : InfinitePlace F => markedBad (T := T) (fun t => arch (t,v))
    let c := fun u y => torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
      (fun i => (pureColumnWeight e ιe (freq u) i : F))
    let first := fun u y => jetConvolution (a u y) (c u y)
    let second := fun u y => torusJet (gridTorus label Q y) (χ u) (fun i => (weights u i : F))
    (∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ count) →
    (∀ v x, (sample.filter fun y => x+y ∈ bad' v).card ≤ count) →
    (∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        (jetConvolution (first u i) (second u i) k)‖ ≤ (2:ℝ)^recvHeight) →
    jetRowCosts p place J (fun u y j (_ : Unit) => jetConvolution (first u y) (second u y) j)
      R count ((m:ℝ)*R^cost*Real.log 2) ((m:ℝ)*R^cost) ((m:ℝ)*R^cost) := by
  intro R J d H₀ x hfin harch
  let _ := (sectionConstants C).toAlgebra
  intro h D P hp Z B₀ B G₁ H₁ hB₀ hB₀' hB' hG₁₀ hG₁' hd he hc hw₁ hx hpA hwA hG hB ha hH hN hb hG₁
  intro a bad bad' c first second hbad hbad' hrecv
  have hR : 0 < R := smoothR_pos _
  let aMax := (m:ℝ)*R^(towerLargeExponent d₀ w)
  have costs := scale B₀ B G₁ (ballThreshold F) recvHeight 0 hB₀ hB₀' hB hB' hG₁₀ hG₁'
    hball hrx le_rfl (pow_nonneg hR.le w)
  refine trueTowerCosts e ιe label p place C Q pureLabel hl J freq q ok arch R₀ hQ χ weights
    (by positivity) hχ hw f₀ a₀ hf₀ ha₀ hcost R count _ _ _ recvHeight aMax sample hs hcard
    (by unfold aMax; positivity) hpos' hfin harch D P hp d b H₀ G B₀ B G₁ H₁ hd he hc hw₁ hx hpA hwA
    hG hB ha hH hN hb hG₁ hbad hbad' hrecv costs.1 ?_ ?_ ?_ ?_
  · intro v
    exact (scale B₀ B G₁ (ballThreshold F) recvHeight (a₀ v) hB₀ hB₀' hB hB' hG₁₀ hG₁'
      hball hrx (ha₀ v) (ha₀' v)).2.1
  · rw [hcard]
    exact costs.2.2.1
  · rw [hcard]
    exact costs.2.2.2.1
  · rw [hcard]
    exact costs.2.2.2.2

#print axioms scaledTowerCosts
end Q484.Mixed
