import Q484.OneEquation.LayerFinrankBound
import Q484.MixedFull.TowerArithmeticGeometry
open Finset
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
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

open NormedSpace Q484.Signed Q484.Criterion Q484.OnePlaceFull Q484.TraceFull
open Q484.AddChange Q484.AddSection Q484.AddGraph
set_option backward.isDefEq.respectTransparency true

def MarkedArithmeticAt {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    [IsAlgClosed L] [CompleteSpace L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {n : ℕ} {T : Type} [Fintype T] (g : ℕ)
    (R : E.points × Additive (T → Kˣ))
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ)
    {ρ : Type} [Fintype ρ] {dim l : ℕ} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T)) : Prop :=
    let v₀ := markedPlace (IsScalarTower.toAlgHom ℚ K L).toRingHom
    ∀ [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    ∃ c₀ : ℕ, ∀ {m D' : ℕ → ℕ} (_ : PaperScale m D') (k d c w : ℕ) (_ : c₀ ≤ c)
    (_ : max 41 (d+3) + max 41 (d+3) + 1 ≤ w) (_ : 64*(g+5)+1 ≤ w),
    ∀ᶠ j in atTop,
    let N := m j ^ (k+1)
    ∀ [NeZero N] (_ : ¬ p ∣ N) (F : IntermediateField K Ω) [NumberField F]
      [FiniteDimensional K F]
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (incl : ∀ t, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K L)) →+* receiveField F p v₀ t)
    (iso : ∀ t, Isometry (incl t))
    (baseEq : ∀ t a, incl t (groundMap p (IsScalarTower.toAlgHom ℚ K L) a) =
      algebraMap F (receiveField F p v₀ t) (algebraMap K F a)),
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
      (m j:ℝ)^((k+1)*(Fintype.card (Fin n)^2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1) →
    towerArithmetic C bix ιe D p v₀ (m j) d c w label Q

theorem marked_layer_arithmetic {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    {n : ℕ} (hdg : n = 2*g) {T : Type} [Fintype T]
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
    (mem : ∀ i, Sum.elim v ww i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L)))
    {Cbad : ℕ} (recv : MarkedReceivers (Ω := Ω) E p R ep v ww good C B δ Cbad mem)
    (bound : ∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v)))
    (he : f ≫ projection I K = A.variety.hom)
    (hU : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K:=K) A)
    (hsil : SilvermanHeight (K:=K) A)
    (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (hiU : f ⁻¹ᵁ U K i ≠ ⊥) :
    MarkedArithmeticAt (Ω := Ω) (L := L) E p g R expE C D bix ιe := by
  unfold MarkedArithmeticAt
  run_tac do dbg_trace "LP_TACTIC 117"
  intro v₀ hm hv₀
  run_tac do dbg_trace "LP_TACTIC 118"
  obtain ⟨c₀,geom⟩ := towerArithmeticGeometry (Ω := Ω) (p := p) E hM f fw i hn g hg hdim hdg
    R expE onto ker ep v ww hs ctrl hD bix ιe zero add hd hd1 hv hw v₀ he hU count hggk hsil hc
    bost hiU (n^2+n+Fintype.card T+3)
  run_tac do dbg_trace "LP_TACTIC 121"
  refine ⟨c₀,?_⟩
  run_tac do dbg_trace "LP_TACTIC 122"
  intro m D' scale k d c w hcount hw₀ hw₁
  run_tac do dbg_trace "LP_TACTIC 123"
  refine ((geom scale (Nat.succ_pos k) d c w hcount hw₀ hw₁).and
    (scale.m_top.eventually (eventually_ge_atTop 1))).mono ?_
  run_tac do dbg_trace "LP_TACTIC 125"
  intro j data
  run_tac do dbg_trace "LP_TACTIC 126"
  have hj := data.1
  run_tac do dbg_trace "LP_TACTIC 127"
  have hjpos := data.2
  run_tac do dbg_trace "LP_TACTIC 128"
  intro N nz hpN F nf fin Q hQ label hl hi ho incl iso baseEq hfield
  run_tac do dbg_trace "LP_TACTIC 129"
  have degree := layer_finrank_bound (F := F) (T := T) (n := n) (k := k) hjpos hfield
  run_tac do dbg_trace "LP_TACTIC 130"
  obtain ⟨τ,φ,isom,hpoint,hbase,_⟩ := marked_arithmetic_lifts (Ω := Ω) E p R ep v ww good C B δ
    Cbad mem recv hpN F expE onto ker Q hQ label hl hi ho hD bix ιe incl iso baseEq
  let point := fun z : ↥(receivingPlaces F v₀) => fun i =>
    incl ((receivingIndex F v₀).symm z) ⟨Sum.elim v ww i,mem i⟩
  run_tac do dbg_trace "LP_TACTIC 134"
  exact hj hpN F degree τ Q hQ label hl hi ho (bound N hpN) φ point isom hpoint hbase

#print axioms marked_layer_arithmetic
end Q484.OneEquation
