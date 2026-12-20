import Q484.MixedFull.TrueTowerMeasured
import Q484.MixedFull.GridTorusEnvelope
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

theorem trueTowerCosts [Fintype S] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (C : RegularChart E.total base ρ)
    (Q : vectorPoints E T F) (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (J : ℕ) (freq : S → BoundedFrequency l m)
    (q : S → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (R₀ : E.points × Additive (T → Kˣ)) (hQ : N • Q = vectorMarked E T R₀)
    (χ : S → T → ℤ) (weights : S → Fin l → ℤ)
    {U V Htor : ℝ} (hU : 0 ≤ U) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ U)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ V)
    (f₀ : FinitePlace F → ℝ) (a₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ v, 0 ≤ f₀ v) (ha₀ : ∀ v, 0 ≤ a₀ v) (hcost : ∀ v, coefficientCost v f₀ a₀ ≤ Htor)
    (R : ℝ) (count : ℕ) (cost recv size recvHeight aMax : ℝ)
    (sample : Finset W) (hs : sample.Nonempty) (hcard : sample.card = ⌈R^31⌉₊^2)
    (hpos : 0 ≤ aMax) (hpos' : 0 ≤ recvHeight) :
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
    ∀ (d b : ℕ) (H₀ G B₀ : ℝ) (B G₁ : ℝ)
      (H₁ : FinitePlace F → ℝ),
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
    let H := trueVectorCost ρ dim l J d b H₀ G B₀
    let deg := d+J*b
    let L := Real.log (Fintype.card (JetIndex l (J+1)) : ℝ) +
      (max 0 (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H₀ G) +
        B * (deg:ℝ) + Real.log (((deg:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))) +
        J * Real.log (max 1 (m:ℝ)))
    let reg := (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H₀ G + H₀) +
      G₁ * deg + Real.log (J.factorial : ℝ) + L
    let c := fun u y => torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
      (fun i => (pureColumnWeight e ιe (freq u) i : F))
    let first := fun u y => jetConvolution (a u y) (c u y)
    let second := fun u y => torusJet (gridTorus label Q y) (χ u) (fun i => (weights u i : F))
    let card := (Fintype.card (JetIndex l (J+1)) : ℝ)
    let Hfirst := H + (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) + Real.log (card+1)
    let torus := U * Htor + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)
    let height := Hfirst + torus + Real.log (card+1)
    let Hbudget := (reg + torus + Real.log card) / Real.log 2
    let B' := ⌈(ballThreshold F + sample.card * height) / Real.log 2⌉₊
    let A' := (2*(count:ℝ)+2)*((sample.card:ℝ)+count+1)
    (∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ count) →
    (∀ v x, (sample.filter fun y => x+y ∈ bad' v).card ≤ count) →
    (∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        (jetConvolution (first u i) (second u i) k)‖ ≤ (2:ℝ)^recvHeight) →
    0 ≤ height →
    (∀ v, (L + (U*a₀ v + J * Real.log (max 1 V)) + Real.log card) / Real.log 2 ≤ aMax) →
    ((B':ℝ) + (Hbudget+recvHeight) + count*(sample.card:ℝ)^2 + A') * Real.log 2 ≤ cost →
    max (B':ℝ) (recvHeight+count*(sample.card:ℝ)^2) ≤ recv →
    aMax + A' ≤ size →
    jetRowCosts p place J (fun u y j (_ : Unit) => jetConvolution (first u y) (second u y) j)
      R count cost recv size := by
  intro x hfin harch
  let _ := (sectionConstants C).toAlgebra
  intro h D P hp Z d b H₀ G B₀ B G₁ H₁ hd he hc hw₁ hx hpA hwA hG hB ha hH hN hb hG₁
  intro a bad bad' H deg L reg c first second card Hfirst torus height Hbudget B' A'
  intro hbad hbad' hrecv hheight hmax hsum hrx hax
  obtain ⟨f,hf,hL,hreg,hjoint,hfinite,hcomplex⟩ :=
    trueTowerMeasured e ιe label C Q pureLabel hl J freq q ok arch D P hp d b H₀ G B₀ B G₁
      H₁ hd he hc hw₁ hx hpA hwA hG hB ha hH hN hb hG₁
  refine trueGridReceiving p place J first x (fun i : W => i.1.val) (gridTorus label Q) χ weights
    (NeZero.pos N) (fun i => i.1.isLt.le) (gridTorus_pow label Q R₀ hQ) hU hχ hw
    f₀ a₀ hf₀ ha₀ hcost hfin harch R count cost recv size sample bad bad' Hfirst reg recvHeight aMax
    f (fun _ => L) hjoint hfinite hcomplex hf (fun _ => hL) hreg hs hcard ?_ ?_ hpos hpos' hrecv
    hheight hmax hsum hrx hax
  · intro v z
    refine le_trans (Finset.card_le_card ?_) (hbad v z)
    intro y hy
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hy)
  · intro v z
    refine le_trans (Finset.card_le_card ?_) (hbad' v z)
    intro y hy
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hy)

#print axioms trueTowerCosts
end Q484.Mixed

