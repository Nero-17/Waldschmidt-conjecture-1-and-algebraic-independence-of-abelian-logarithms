import Q484.HeightFull.N7BaseJet24
import Q484.HeightFull.N7FullAddress26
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

theorem n7FullJoint27 (C : RegularChart E.total base ρ)
    (Q : vectorPoints E T F) (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (J : ℕ) (freq : S → BoundedFrequency l m)
    (q : S → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (rows : Finset W) (count : ℕ) (hs : rows.Nonempty)
    (hf : ∀ v (x : W), (rows.filter fun y => x+y ∈ markedBad (T := T) (fun t => ok (t,v))).card ≤
      (Fintype.card T+1)*(2*count))
    (har : ∀ v (x : W), (rows.filter fun y => x+y ∈ markedBad (T := T) (fun t => arch (t,v))).card ≤
      (Fintype.card T+1)*(2*count)) :
    let address := (gridEncoding ιe N).symm
    let sample := rows.map (gridEncoding ιe N).toEquiv.toEmbedding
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
    let baseJet := fun u i => Q484.Mixed.jetConvolution (a u (address i)) (c u (address i))
    let finiteBad := fun v => Finset.univ.filter fun i => address i ∈ bad v
    let complexBad := fun v => Finset.univ.filter fun i => address i ∈ bad' v
    (∀ y, address y = mixedOrder ιe N (Multiplicative.ofAdd y)) ∧
    (∀ y, fullGridEquiv (Fin n ⊕ T) N (address y) ∘ ιe = residuePoint y) ∧
    sample.Nonempty ∧ sample.card = rows.card ∧
    (∀ v (x : Fin l → ZMod N), (sample.filter fun y => x+y ∈ finiteBad v).card ≤
      (Fintype.card T+1)*(2*count)) ∧
    (∀ v (x : Fin l → ZMod N), (sample.filter fun y => x+y ∈ complexBad v).card ≤
      (Fintype.card T+1)*(2*count)) ∧
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧ 0 ≤ L ∧
      (∀ s, coefficientCost s f (fun _ => L) ≤ reg) ∧
      (∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ baseJet u y j = z)
        (H + (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) +
         Real.log ((Fintype.card (JetIndex l (J+1)) : ℝ) + 1))) ∧
      (∀ (v : FinitePlace F) u i, i ∉ finiteBad v → ∀ k, (∑ j, k j) ≤ J →
        v (baseJet u i k) ≤ Real.exp (f v)) ∧
      (∀ (v : InfinitePlace F) u i, i ∉ complexBad v → ∀ k, (∑ j, k j) ≤ J →
        ‖v.embedding (baseJet u i k)‖ ≤ Real.exp L) := by
  intro address sample
  let _ := (sectionConstants C).toAlgebra
  intro h D P hp Z d b H₀ G B₀ B G₁ H₁ hd he hc hw hx hpA hwA hG hB ha hH hN hb hG₁
  intro a bad bad' H deg L reg c baseJet finiteBad complexBad
  obtain ⟨order,resid,nonempty,card,finiteCount,complexCount⟩ :=
    n7FullAddress26 ιe rows count ok arch hs hf har
  refine ⟨order,resid,nonempty,card,finiteCount,complexCount,?_⟩
  exact n7BaseJet24 e ιe label address C Q pureLabel hl J freq q ok arch D P hp d b H₀ G B₀ B G₁
    H₁ hd he hc hw hx hpA hwA hG hB ha hH hN hb hG₁

#print axioms n7FullJoint27
end Q484.Mixed
