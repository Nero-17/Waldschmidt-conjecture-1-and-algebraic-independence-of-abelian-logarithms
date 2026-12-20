import Q484.MixedFull.TrueTowerAtGood
import Q484.QuantFull.PureTowerRegularPlaces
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

theorem trueRegularProduct {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g) (_ : ¬ p ∣ N)
    {T : Type} [Fintype T] [DecidableEq T]
    (R : E.points × Additive (T → Kˣ)) (F : IntermediateField K Ω)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (w : T → L)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = ep (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * w i))
    {ρ : Type} [Fintype ρ] {dim l : ℕ}
    {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v w u‖ ≤ δ/2)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord H (Y + ep (t • v))),

    ∀ (hw : ∀ i, ‖w i‖ ≤ (p:ℝ)⁻¹/2) {Place : Type} (places : Finset Place)
      (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
      [∀ v, CharZero (Kv v)] [∀ v, CompleteSpace (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
      (embed : ∀ v, F →+* Kv v) (φ : ∀ v, Kv v →+* L)
      (point : ∀ v, Fin n ⊕ T → Kv v)
      (isom : ∀ t x, ‖φ t x‖ = ‖x‖)
      (hpoint : ∀ t j, φ t (point t j) = Sum.elim v w j)
      (hbase : ∀ t a, φ t (embed t (algebraMap K F a)) = algebraMap K L a)
      (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
      (hpure : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
      (bad : Place → Finset (FullGrid (Fin n ⊕ T) N))
      (accept : ↥places → Bool → FullGrid (Fin n) N → Prop)
      (hbad : ∀ v : ↥places, bad v.val = markedBad (accept v))
      (hkeep : ∀ v s y, accept v s y → chartKeep C (if s then 0 else Q.1) pureLabel y)
      (hcoord : ∀ v s y, accept v s y → ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
        ‖embed v (sectionValue C.U (C.coord t)
          (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left (keep j))‖ ≤ H)
      (t₀ : Fin l) {U : Type} {m : ℕ} (freq : U → BoundedFrequency l m)
      (χ : U → T → ℤ) (weight : U → Fin l → ℤ)
      (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
      (bits d₀ cut r : ℕ) (hm : 1 ≤ m) (hr : d₀+3 ≤ r) (hr' : 41 ≤ r)
      (hc : jetOrder m ≤ cut)
      (hR : 5 ≤ smoothR m) (hh : H ≤ (2:ℝ)^(smoothR m))
      (hiδ : δ⁻¹ ≤ (2:ℝ)^(smoothR m)) (hpr : (p:ℝ) ≤ (2:ℝ)^(smoothR m))
      (hb : (bits:ℝ) ≤ m * smoothR m^(d₀+3))
      (hq : ∀ v₀ u m, ‖embed v₀ ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
      (hdeg : ∀ u, (q u).totalDegree ≤ ⌊(m:ℝ)*smoothR m^(d₀+3)⌋₊),
    let J := jetOrder m
    let Y := FullGrid (Fin n ⊕ T) N
    let h := mixedDirectionIndex e ιe
    let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h C D label y cut (max J (∑ i, j i)) (q u) j
    let a₀ := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q u)
      (mixedCoordinates e h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map e)).1))
    let t := fun u y => torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
      (fun i => (pureColumnWeight e ιe (freq u) i : F))
    let a := fun u y => Q484.Mixed.jetConvolution (a₀ u y) (t u y)
    let P := fun u y => Q484.Mixed.jetConvolution (P₀ u y) (fun j => MvPolynomial.C (t u y j))
    ∀ (v₀ : ↥places) u y, y ∉ bad v₀.val → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v₀ (Q484.Mixed.jetConvolution (a u y)
        (torusJet (gridTorus label Q y) (χ u) (fun i => (weight u i : F))) j)‖ ≤
        (2:ℝ)^((m:ℝ)*smoothR m^(r+r+1)) := by
  obtain ⟨_,grid⟩ := pureTowerRegularPlaces (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim
  intro n N inst hdg hp T ft dt R F expE onto ker Q hQ label hl hi ho ep v w hs
  intro ρ fr dim l base params good C H δ D ctrl hD τ e ιe zero add hd hd1 hv bound
  intro hw Place places Kv normKv charKv compKv ultraKv embed φ point isom hpoint hbase
  intro pureLabel hpure bad accept hbad hkeep hcoord t₀ U m freq χ weight q bits d₀ cut r
  intro hm hr hr' hc hR hh hiδ hpr hb hq hdeg J Y h P₀ a₀ t a P
  obtain ⟨_,σ,_,z,_,_,b,except,_,hregular,_,_,_,_,_,_,hpv,hu,hζ,hy,ha⟩ :=
    grid hdg hp R F expE onto ker Q hQ label hl hi ho ep v w hs ctrl hD τ e ιe
      zero add hd hd1 hv bound hw places Kv embed φ point isom hpoint hbase freq q bits
      ⌊(m:ℝ)*smoothR m^(d₀+3)⌋₊ cut J hq hdeg
  exact trueTowerAtGood (Fact.out : p.Prime) hp label Q t₀ χ weight places Kv embed point b
    except bad C pureLabel hpure accept hbad hkeep a P hcoord hregular hm hd hr hr' hc
    hR hh hiδ hpr hb hpv hu hζ hy ha

#print axioms trueRegularProduct
end Q484.QuantTheta
