import Q484.MixedFull.TowerArithmeticRegular
import Q484.MixedFull.TrueTowerPolySample
import Q484.QuantFull.PolyArithmetic
open Finset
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
theorem towerArithmeticPolySample {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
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
    {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    (hcard : Fintype.card P = ⌈smoothR m^31⌉₊^2)
    {Cinc height : ℕ}
    (loci : ∀ S : Finset P, (Option (Fin n)) → Finset (↥S → (Fin n → ZMod N)))
    (hbad : ∀ S : Finset P, S.card = g+1 → ∀ j,
      (loci S j).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1))))
    (c₀ q : ℕ) (hcount : (Fintype.card T+1)*(2*c₀) ≤ c)
    (hq : 0 < q) (hc : 2*c₀ ≤ Fintype.card P) (hcg : Fintype.card (Option (Fin n)) * g ≤ 2*c₀)
    (hi : 3 * ((Fintype.card P).choose (g+1) * (Fintype.card (Option (Fin n)) * Cinc)) < N^2)
    (hp : 3 * (Fintype.card P * Fintype.card P) < Fintype.card ((Option (Fin n)) → (Fin n → ZMod N)))
    (ht : 3 * ((((receivingPlaces F v₀).card + Fintype.card (InfinitePlace F)) * Fintype.card (FullGrid (Fin n) N)) *
      (Fintype.card P).choose c₀) < q^c₀)
    (accept : Bool → ↥(receivingPlaces F v₀) → (FullGrid (Fin n) N) → Prop)
    (arch : InfinitePlace F → (FullGrid (Fin n) N) → Prop)
    (other : (P → (Option (Fin n)) → (Fin n → ZMod N)) → Bool → FinitePlace F → (FullGrid (Fin n) N) → Prop)
    (H : Bool → ℝ)
    (ha : ∀ s w y, accept s w y → chartKeep C (if s then 0 else Q.1) pureLabel y)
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
    (hheight₀ : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, mixedGridTuple bix C label y i = z) (smoothR m^2)),
    let emb := gridTorsionEmbed (Fin n) N
    let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun S => incidenceSamples S (productLoci (loci S)))
    (∀ s v (x : FullGrid (Fin n) N), (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ accept s v (x + emb a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N))) →
    (∀ w (x : FullGrid (Fin n) N), (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ arch w (x + emb a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N))) →
    (∀ w x, arch w x → rowHeight C Q.1 pureLabel x w.embedding ≤ (N:ℝ)^height) →
    (N:ℝ)^height ≤ Real.exp (smoothR m^2) →
    (∀ f ∉ incidence, Function.Injective f → ∀ s v, v ∉ receivingPlaces F v₀ → ∀ x : FullGrid (Fin n) N,
      (univ.filter fun i => ¬ other f s v (x + emb (f i))).card ≤ Fintype.card (Option (Fin n)) * g) →
    (∀ f₀ ∉ incidence, Function.Injective f₀ → ∀ s : Bool, ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ r, coefficientCost r f (fun _ => 0) ≤ H s) ∧
      ∀ v ∉ receivingPlaces F v₀, ∀ y, other f₀ s v y →
        ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left
            (keep j)) ≤ Real.exp (f v)) →
    towerArithmetic C bix ιe D p v₀ m d c w label Q ∧ polyArithmetic C bix p v₀ m c w B label := by
  intro n N inst hdg hp T ft dt R F expE onto ker Q hQ label hl hi ho ep v ww hs
  intro ρ fr dim l base params good C B δ D ctrl hD τ bix ιe zero add hd hd1 hv bound
  intro hw v₀ hmax hover nF m d c w t₀ hh hiδ hpr places Kv embed φ point isom hpoint hbase
  intro pureLabel hpure P ftP deP neP hcard Cinc height loci hbad c₀ q hcount
  intro hq hc hcg hi' hp' ht accept arch other H ha hr hm hR r hw' hr' hdr hG hG' hheight hheight₀
  intro emb incidence hac har hhgt hB hother hfin
  obtain ⟨f₀,S,both,hfi,hinj,hne,hsz,_,hf,_,ha',hf₀,ha₀,harch₀,hrec₀,_,har'⟩ :=
    trueTowerPolySample T C Q.1 pureLabel hg hdg loci hbad v₀ c₀ q hq hc hcg hi' hp' ht
      accept arch other hac har hhgt hB hother
  constructor
  · refine towerArithmeticRegular (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg hp R F expE onto ker
      Q hQ label hl hi ho ep v ww hs ctrl hD τ bix ιe zero add hd hd1 hv bound hw v₀
      m d c w t₀ hh hiδ hpr φ point isom hpoint hbase pureLabel hpure both S hne (hsz.trans hcard)
      accept (other f₀) H ha (hfin f₀ hfi hinj) hr hm hR r hw' hr' hdr hG hG' hheight har' ?_ ?_
    · intro z x
      refine le_trans (Finset.card_le_card ?_) ((hf z x).trans hcount)
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact hy
    · intro z x
      refine le_trans (Finset.card_le_card ?_) ((ha' z x).trans hcount)
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact hy
  · obtain ⟨_,_,H₁,hpos,hN,hf₁,hcost⟩ :=
      trueTowerFiniteBare p v₀ C Q.1 pureLabel accept (other f₀) H B (hfin f₀ hfi hinj) hr
    have h2 : smoothR m^2 ≤ smoothR m^w := pow_le_pow_right₀ (by linarith) (by omega)
    let ok := fun sv : Bool × FinitePlace F => jointGood v₀ (accept true) (other f₀ true) sv.2
    let goodArch := fun sv : Bool × InfinitePlace F => both (true,sv.2)
    refine ⟨pureLabel,ok,goodArch,S,smoothR m^2,_,H₁,hpure,hne,hsz.trans hcard,
      sq_nonneg _,h2,hG,hG',hheight₀,harch₀,hpos,hN,?_,hcost,?_,?_,?_⟩
    · exact fun v _ z hz => hf₁ v true z hz
    · intro z x
      refine le_trans (Finset.card_le_card ?_) ((hf₀ z x).trans hcount)
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact hy
    · intro z x
      refine le_trans (Finset.card_le_card ?_) ((ha₀ z x).trans hcount)
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact hy
    · exact fun v s z hz => hr v true z (hrec₀ v s z hz)

#print axioms towerArithmeticPolySample
end Q484.QuantTheta
