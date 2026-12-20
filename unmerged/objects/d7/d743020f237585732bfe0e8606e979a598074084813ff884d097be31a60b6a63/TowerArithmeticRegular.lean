import Q484.MixedFull.TowerArithmeticGood
import Q484.MixedFull.TrueRegularProduct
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

open NormedSpace
theorem towerArithmeticRegular {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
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
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (ww : T → L)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = ep (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * ww i))
    {ρ : Type} [Fintype ρ] {dim l : ℕ}
    {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {B δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C B δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (bix : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v ww u‖ ≤ δ/2)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))),

    ∀ (hw : ∀ i, ‖ww i‖ ≤ (p:ℝ)⁻¹/2)
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    [NumberField F] (m d c w : ℕ) (t₀ : Fin l)
    (hh : B ≤ (2:ℝ)^(smoothR m)) (hiδ : δ⁻¹ ≤ (2:ℝ)^(smoothR m))
    (hpr : (p:ℝ) ≤ (2:ℝ)^(smoothR m)),
    let places := receivingPlaces F v₀
    let Kv := fun z : ↥places => receiveField F p v₀ ((receivingIndex F v₀).symm z)
    let embed := fun z : ↥places => algebraMap F (Kv z)
    ∀ (φ : ∀ z, Kv z →+* L) (point : ∀ z, Fin n ⊕ T → Kv z)
    (isom : ∀ t x, ‖φ t x‖ = ‖x‖)
    (hpoint : ∀ t j, φ t (point t j) = Sum.elim v ww j)
    (hbase : ∀ t a, φ t (embed t (algebraMap K F a)) = algebraMap K L a)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hpure : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (sample : Finset (FullGrid (Fin n ⊕ T) N))
    (hs : sample.Nonempty) (hcard : sample.card = ⌈smoothR m^31⌉₊^2)
    (accept : Bool → ↥(receivingPlaces F v₀) → FullGrid (Fin n) N → Prop)
    (other : Bool → FinitePlace F → FullGrid (Fin n) N → Prop)
    (H : Bool → ℝ)
    (ha : ∀ s w y, accept s w y → chartKeep C (if s then 0 else Q.1) pureLabel y)
    (ho : ∀ s : Bool, ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ r, coefficientCost r f (fun _ => 0) ≤ H s) ∧
      ∀ v ∉ receivingPlaces F v₀, ∀ y, other s v y →
        ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left
            (keep j)) ≤ Real.exp (f v))
    (hr₀ : ∀ (w : ↥(receivingPlaces F v₀)) (s : Bool) y, accept s w y →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
        ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left
            (keep j))‖ ≤ B)
    (hm : 1 ≤ m) (hR : 5 ≤ smoothR m) (r : ℕ) (hw₀ : r+r+1 ≤ w)
    (hw' : 41 ≤ r) (hdr : d+3 ≤ r)
    (hG : 0 ≤ H false + H true + Real.log N + Real.log (max 1 B))
    (hG' : H false + H true + Real.log N + Real.log (max 1 B) ≤ smoothR m^w)
    (hheight : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple bix C label Q y i = z) (smoothR m^2))
    (ha' : ∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C (if b then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp (smoothR m^2)),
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
    towerArithmetic C bix ιe D p v₀ m d c w label Q := by
  intro n N inst hdg hp T ft dt R F expE onto ker Q hQ label hl hi ho ep v ww hs
  intro ρ fr dim l base params good C B δ D ctrl hD τ bix ιe zero add hd hd1 hv bound
  intro hw v₀ hmax hover nF m d c w t₀ hh hiδ hpr places Kv embed φ point isom hpoint hbase
  intro pureLabel hpure arch sample hne hcard accept other H ha ho' hr hm hR r hw' hr' hdr
  intro hG hG' hheight ha' ok R' σ len recvHeight bad bad' hbad hbad'
  refine towerArithmeticGood C bix ιe D p v₀ m d c w label Q pureLabel hpure arch sample
    hne hcard accept other H B ha ho' hr hm hR r hw' hr' hdr hG hG' hheight ha' hbad hbad' ?_
  intro ft' bits poly hbits hdeg hq
  exact trueRegularProduct (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg hp R F expE onto ker
    Q hQ label hl hi ho ep v ww hs ctrl hD τ bix ιe zero add hd hd1 hv bound hw places Kv
    embed φ point isom hpoint hbase pureLabel hpure bad (fun z s => accept s z)
    (fun z => trueTowerMarkedJoint (T:=T) v₀ accept
      (fun s v y => other s v y ∧ chartKeep C (if s then 0 else Q.1) pureLabel y) z)
    (fun z s => ha s z) hr t₀ id (sourceTorusFreq ιe)
    (fun freq => gridWeight ιe (sourceTorusFreq ιe freq)) poly bits d (jetOrder m) r hm hdr hr'
    le_rfl hR hh hiδ hpr hbits hq hdeg

#print axioms towerArithmeticRegular
end Q484.QuantTheta
