import Q484.MixedFull.TowerArithmeticPolyEventually
import Q484.MixedFull.TowerArchPowerMixed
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
open Q484.AddChange Q484.AddSection Q484.AddGraph
set_option backward.isDefEq.respectTransparency false
theorem towerArithmeticPolyGeometry {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    {n : ℕ} (hdg : n = 2*g) {T : Type} [Fintype T] [DecidableEq T]
    (R : E.points × Additive (T → Kˣ))
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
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
    (bix : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v ww u‖ ≤ δ/2)
    (hw : ∀ i, ‖ww i‖ ≤ (p:ℝ)⁻¹/2)
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (he : f ≫ projection I K = A.variety.hom)
    (hU : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K:=K) A)
    (hsil : SilvermanHeight (K:=K) A)
    (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (hiU : f ⁻¹ᵁ U K i ≠ ⊥)
    (fieldPower : ℕ) :
    ∃ c₀ : ℕ, ∀ {m D' : ℕ → ℕ} (_ : PaperScale m D') {k : ℕ} (_ : 0 < k)
    (d c w : ℕ) (_ : c₀ ≤ c)
    (_ : max 41 (d+3) + max 41 (d+3) + 1 ≤ w) (_ : 64*(g+5)+1 ≤ w),
    ∀ᶠ j in atTop,
    let N := m j ^ k
    ∀ [NeZero N] (_ : ¬ p ∣ N) (F : IntermediateField K Ω) [NumberField F]
    (_ : Module.finrank ℚ F ≤ N^fieldPower) (τ : F →ₐ[K] ℂ)
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))),

    let places := receivingPlaces F v₀
    let Kv := fun z : ↥places => receiveField F p v₀ ((receivingIndex F v₀).symm z)
    let embed := fun z : ↥places => algebraMap F (Kv z)
    ∀ (φ : ∀ z, Kv z →+* L) (point : ∀ z, Fin n ⊕ T → Kv z)
    (isom : ∀ t x, ‖φ t x‖ = ‖x‖)
    (hpoint : ∀ t j, φ t (point t j) = Sum.elim v ww j)
    (hbase : ∀ t a, φ t (embed t (algebraMap K F a)) = algebraMap K L a),
    towerArithmetic C bix ιe D p v₀ (m j) d c w label Q ∧
      polyArithmetic C bix p v₀ (m j) c w B label := by
  have hn' : 0 < n := by omega
  have hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U := by rw [hU]; exact le_rfl
  obtain ⟨ε,height,hε,hε',harch⟩ := towerArchPowerMixed (Ω:=Ω) C R params hc bost f i hiU hC hn'
  refine ⟨(Fintype.card T+1)*(2*markedSampleCount n g fieldPower ε),?_⟩
  intro m D' scale k hk d c w hcount hw₀ hw₁
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 harch
  filter_upwards [towerArithmeticPolyEventually (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg R expE
    onto ker ep v ww hs ctrl hD bix ιe zero add hd hd1 hv hw v₀ he hU count hggk hsil
    scale hk d c w fieldPower height (ιe.symm (.inl ())) hε hε' hcount hw₀ hw₁,
    scale.m_top.eventually (eventually_ge_atTop N₀)] with j ar hj
  intro N inst hp F nf hF τ Q hQ label hl hi ho bound places Kv embed φ point isom hpoint hbase
  have hN : N₀ ≤ N := hj.trans (Nat.le_self_pow hk.ne' _)
  obtain ⟨pureLabel,hpure,hip,arch⟩ := hN₀ N hN F Q hQ label expE ker hl
  obtain ⟨arch',har,hheight⟩ := arch (q:=⌊(N:ℝ)^ε⌋₊) le_rfl
  exact ar hp F hF τ Q hQ label hl hi ho bound φ point isom hpoint hbase pureLabel hpure hip
    arch' har hheight

#print axioms towerArithmeticPolyGeometry
end Q484.QuantTheta
