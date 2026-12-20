import Q484.MixedFull.TrueTowerAtPlaces
import Q484.MixedFull.TrueTowerMarkedBlock
import Q484.MixedFull.TrueProductScaled
import Q484.MixedFull.MarkedSynchronousSample
import Q484.QuantFull.PureTowerPlaces
open Q484.Scales
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.CompareFull
set_option maxRecDepth 8192
set_option maxHeartbeats 5600000

theorem trueTowerAtGood {K F T U : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} [Fintype T] [DecidableEq T]
    {n N p l : ℕ} [NeZero N] (hp : p.Prime) (hN : ¬ p ∣ N)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (t₀ : Fin l) (χ : U → T → ℤ) (weight : U → Fin l → ℤ)
    {Place : Type} (places : Finset Place)
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    [∀ v, CharZero (Kv v)] [∀ v, CompleteSpace (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
    (embed : ∀ v, F →+* Kv v) (point : ∀ v, Fin n ⊕ T → Kv v)
    (b : Place → Fin n ⊕ T → ZMod N) (except : ↥places → Finset (FullGrid (Fin n ⊕ T) N))
    (bad : Place → Finset (FullGrid (Fin n ⊕ T) N))
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (accept : ↥places → Bool → FullGrid (Fin n) N → Prop)
    (hbad : ∀ v : ↥places, bad v.val = markedBad (accept v))
    (hkeep : ∀ v s y, accept v s y → chartKeep C (if s then 0 else Q.1) pureLabel y)
    (a : U → FullGrid (Fin n ⊕ T) N → (Fin l → ℕ) → F)
    (P : U → FullGrid (Fin n ⊕ T) N → (Fin l → ℕ) → MvPolynomial (Fin n ⊕ T) F)
    {bits m r d₀ cut : ℕ} {H δ : ℝ}
    (hcoord : ∀ v s y, accept v s y → ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
      ‖embed v (sectionValue C.U (C.coord t)
        (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left (keep j))‖ ≤ H)
    (hregular : ∀ (v : ↥places) (x : FullGrid (Fin n ⊕ T) N),
       (∀ a : Option (Fin n ⊕ T),
         ∃ hx : (gridBlock Q label x a).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
         ∀ j, ‖embed v (sectionValue C.U (C.coord j) (gridBlock Q label x a).1.toMul.left hx)‖ ≤ H) →
       x ∉ except v)
    (hm : 1 ≤ m) (hδ : 0 < δ) (hw : d₀+3 ≤ r) (hw' : 41 ≤ r)
    (hc : jetOrder m ≤ cut) :
    let R := smoothR m
    let J := jetOrder m
    let Y := FullGrid (Fin n ⊕ T) N
    let B := (2:ℝ)^bits * (max 1 H)^⌊(m:ℝ)*R^(d₀+3)⌋₊ / δ^J
    let ev := fun v₀ => (MvPolynomial.eval (point v₀)).comp (MvPolynomial.map (embed v₀))
    5 ≤ R → H ≤ (2:ℝ)^R → δ⁻¹ ≤ (2:ℝ)^R → (p:ℝ) ≤ (2:ℝ)^R →
    (bits:ℝ) ≤ m * R^(d₀+3) →
      (∀ t : ↥places, ‖(p : Kv t)‖ = (p:ℝ)⁻¹) →
      (∀ t : ↥places, ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) →
      (∀ x i, (gridRoot label x i : F)^N = 1) →
      (∀ (t : ↥places) (x : Y) i, embed t (gridTorus label Q x i : F) =
        exp ((((markAddEquiv (b t.val) x).1.val : Kv t) / N) * point t (.inr i)) *
        embed t (gridRoot label (markAddEquiv (b t.val) x) i : F)) →
      (∀ (v₀ : ↥places) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
       ‖embed v₀ (a u x j) - ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J ∧
       ‖ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (p:ℝ)^J) →
    ∀ (v : ↥places) u y, y ∉ bad v.val → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v (Q484.Mixed.jetConvolution (a u y)
        (torusJet (gridTorus label Q y) (χ u) (fun i => (weight u i : F))) j)‖ ≤
        (2:ℝ)^((m:ℝ)*R^(r+r+1)) := by
  intro R J Y B ev hR hh hi hpr hb hpv hu hz hy ha v u y hgood' j hj
  have hgood (z : ↥places) (x : FullGrid (Fin n ⊕ T) N) (hx : x ∉ bad z.val) : x ∉ except z := by
    rw [hbad z] at hx
    exact hregular z x (trueTowerMarkedBlock C Q label pureLabel hl (accept z) (embed z) H
      (hkeep z) (hcoord z) x hx)
  exact trueProductScaled (embed v) hp (hpv v) (point v) (hu v) (χ u) hN
    (markAddEquiv (b v.val) y).1.val (gridRoot label (markAddEquiv (b v.val) y))
    (hz _) (gridTorus label Q y) (hy v y) t₀ (weight u) (a u y)
    (P u (markAddEquiv (b v.val) y)) hm hδ hw hw' hc hR hh hi hpr hb
    (ha v u y (hgood v y hgood')) j hj

#print axioms trueTowerAtGood
end Q484.QuantTheta
