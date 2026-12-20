import Q484.QuantFull.TowerArithmetic
import Q484.MixedFull.TrueFiniteDyadic
import Q484.MixedFull.TrueTowerAtGood
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

theorem towerArithmeticGood {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n dim l N : ℕ} [NeZero N]
    {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (m d c w : ℕ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (sample : Finset (FullGrid (Fin n ⊕ T) N))
    (hs : sample.Nonempty) (hcard : sample.card = ⌈smoothR m^31⌉₊^2)
    (accept : Bool → ↥(receivingPlaces F v₀) → FullGrid (Fin n) N → Prop)
    (other : Bool → FinitePlace F → FullGrid (Fin n) N → Prop)
    (H : Bool → ℝ) (B : ℝ)
    (ha : ∀ s w y, accept s w y → chartKeep C (if s then 0 else Q.1) pureLabel y)
    (ho : ∀ s : Bool, ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ r, coefficientCost r f (fun _ => 0) ≤ H s) ∧
      ∀ v ∉ receivingPlaces F v₀, ∀ y, other s v y →
        ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left
            (keep j)) ≤ Real.exp (f v))
    (hr : ∀ (w : ↥(receivingPlaces F v₀)) (s : Bool) y, accept s w y →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
        ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left
            (keep j))‖ ≤ B)
    (hm : 1 ≤ m) (hR : 5 ≤ smoothR m) (r : ℕ) (hw : r+r+1 ≤ w)
    (hw' : 41 ≤ r) (hd : d+3 ≤ r)
    (hG : 0 ≤ H false + H true + Real.log N + Real.log (max 1 B))
    (hG' : H false + H true + Real.log N + Real.log (max 1 B) ≤ smoothR m^w)
    (hheight : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple bix C label Q y i = z) (smoothR m^2))
    (ha' : ∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C (if b then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp (smoothR m^2)) :
    let ok := fun sv : Bool × FinitePlace F => jointGood v₀ (accept sv.1)
      (fun v y => other sv.1 v y ∧ chartKeep C (if sv.1 then 0 else Q.1) pureLabel y) sv.2
    let R := smoothR m
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let bound := (m:ℝ)*R^(d+3)
    let recvHeight := (m:ℝ)*R^(r+r+1)
    let bad := fun v : FinitePlace F => markedBad (T := T) (fun t => ok (t,v))
    let bad' := fun v : InfinitePlace F => markedBad (T := T) (fun t => arch (t,v))
    (∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ c) →
    (∀ v x, (sample.filter fun y => x+y ∈ bad' v).card ≤ c) →
    (∀ [Fintype (BoundedFrequency l m)] (bits : ℕ) (poly : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ bound →
      (∀ w, (poly w).totalDegree ≤ ⌊bound⌋₊) →
      (∀ v : ↥(receivingPlaces F v₀), ∀ u j,
        ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm v))
          ((poly u).coeff j)‖ ≤ (2:ℝ)^bits) →
      let rows := fun freq : BoundedFrequency l m =>
        let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
          C D ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
        let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
          (fun i => (pureColumnWeight bix ιe freq i : F))
        let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
          (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
        fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      ∀ (w : ↥(receivingPlaces F v₀)) freq i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ jetOrder m →
      ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
        (rows freq i k)‖ ≤ (2:ℝ)^recvHeight) →
    towerArithmetic C bix ιe D p v₀ m d c w label Q := by
  intro ok R σ bound recvHeight bad bad' hbad hbad' hrecv
  obtain ⟨_,_,_,H₁,hn,hN,hb,hcost⟩ :=
    trueTowerFiniteBranches p v₀ C Q.1 pureLabel accept other H B ha ho hr
  have hR' : 1 ≤ R := by unfold R; linarith
  have h2 : R^2 ≤ R^w := pow_le_pow_right₀ hR' (by omega)
  have h0 : 0 ≤ R := zero_le_one.trans hR'
  refine ⟨pureLabel,ok,arch,recvHeight,sample,R^2,R^2,_,H₁,hl,hs,hcard,by unfold recvHeight; positivity,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR' hw) (Nat.cast_nonneg _),
    sq_nonneg _,h2,h2,hG,hG',hheight,sq_nonneg _,ha',hn,hN,hb,hcost,hbad,hbad',?_⟩
  intro ft bits poly hbits hdeg _ _ hfin
  exact hrecv bits poly hbits hdeg (fun v u j =>
    receiveFiniteDyadic p v₀ ((receivingIndex F v₀).symm v) (fun z => hfin z u j))

#print axioms towerArithmeticGood
end Q484.QuantTheta
