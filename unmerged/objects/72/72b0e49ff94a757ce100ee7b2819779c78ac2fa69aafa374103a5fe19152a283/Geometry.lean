import Q484.MixedFull.TowerArithmeticPolyGeometry
import Q484.ZeroTower.Points
import Q484.ZeroTower.Arch
import Q484.ZeroTower.Finite
import Q484.ZeroTower.Recv
import Q484.ZeroTower.Sample
import Q484.ZeroTower.Regular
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
set_option maxHeartbeats 1200000

open NormedSpace
open Q484.AddChange Q484.AddSection Q484.AddGraph
set_option backward.isDefEq.respectTransparency false
theorem towerArithmeticPolyGeometryAll {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ)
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
  by_cases hg : 0 < g
  · exact towerArithmeticPolyGeometry (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg
      R expE onto ker ep v ww hs ctrl hD bix ιe zero add hd hd1 hv hw v₀ he hU count hggk hsil hc
      bost hiU fieldPower
  have eg : g = 0 := Nat.eq_zero_of_not_pos hg
  subst eg
  have en : n = 0 := hdg
  subst en
  obtain ⟨Harch,arithArch⟩ := zeroTowerArch E C
  obtain ⟨Hfin,_,arithFin⟩ := Q484.ZeroTower.zeroTowerFinite (Ω:=Ω) E C
  refine ⟨0,?_⟩
  intro m D' scale k hk d c w _ hw₀ hw₁
  have top := smooth_top.comp scale.m_top
  have top' := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1:ℝ)<2)).comp top
  filter_upwards [trueVectorHeightScale E f he i C hU.symm R.1 hsil dim scale k,
    gridTupleScale E f he i C hU.symm hsil dim scale k,
    trueOtherTotal scale k 0 B, zeroGridSample scale hk (Fin 0 ⊕ T),
    scale.m_top.eventually (eventually_ge_atTop 1), top.eventually (eventually_ge_atTop 5),
    top.eventually (eventually_ge_atTop Harch), top.eventually (eventually_ge_atTop Hfin),
    top'.eventually (eventually_ge_atTop B), top'.eventually (eventually_ge_atTop δ⁻¹),
    top'.eventually (eventually_ge_atTop (p:ℝ))] with j hheight hheight₀ htotal hsample hm hR hA hF₀ hh hiδ hpr
  intro N inst hp F nf hF τ Q hQ label hl hi ho bound places Kv embed φ point isom hpoint hbase
  letI : Subsingleton (E.ambientPoints F) := Q484.ZeroTower.ambientSubsingleton E expE onto τ
  let pureLabel : (Fin 0 → ZMod N) →+ E.ambientPoints F := 0
  have hpure : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)) := fun _ => Subsingleton.elim _ _
  have hR' : 5 ≤ smoothR (m j) := hR
  have hR₁ : 1 ≤ smoothR (m j) := le_trans (by norm_num : (1:ℝ) ≤ 5) hR'
  have hA' : Harch ≤ smoothR (m j)^2 := le_trans hA (le_self_pow₀ hR₁ (by decide))
  let H : Bool → ℝ := fun _ => smoothR (m j)^(64*(0+5))
  have hF' : ∀ b, Hfin ≤ H b := fun b => le_trans hF₀ (le_self_pow₀ hR₁ (by decide))
  let accept : Bool → ↥(receivingPlaces F v₀) → FullGrid (Fin 0) N → Prop := fun _ _ _ => True
  let other : Bool → FinitePlace F → FullGrid (Fin 0) N → Prop := fun _ _ _ => True
  let arch : Bool × InfinitePlace F → FullGrid (Fin 0) N → Prop := fun _ _ => True
  obtain ⟨S,hne,hsz⟩ := @hsample inst
  have hbrecv := Q484.ZeroTower.recvBase (N:=N) E f i C expE onto ep v zero hU bound
  obtain ⟨ha,hr⟩ := Q484.ZeroTower.recv (E:=E) (B:=B) (p:=p) (C:=C) (N:=N) (F:=F)
    (inferInstance : Subsingleton (E.ambientPoints F)) Q.1 pureLabel v₀ φ isom hbase hbrecv
  obtain ⟨cost,hpos,hcost,hall⟩ := arithFin F
  have hfin : ∀ s : Bool, ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ r, coefficientCost r f (fun _ => 0) ≤ H s) ∧
      ∀ v ∉ receivingPlaces F v₀, ∀ y, other s v y →
        ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left
            (keep j)) ≤ Real.exp (f v) := by
    intro s
    exact ⟨cost,hpos,fun r => (hcost r).trans (hF' s),fun v _ y _ keep j t => hall v _ (keep j) t⟩
  have hb : H false + H true + Real.log N + Real.log (max 1 B) ≤ smoothR (m j)^w :=
    htotal.2.trans (pow_le_pow_right₀ hR₁ hw₁)
  constructor
  · refine towerArithmeticRegularZero (Ω:=Ω) (p:=p) E hM f fw i hn 0 rfl hdim rfl hp R F expE onto ker
      Q hQ label hl hi ho ep v ww hs ctrl hD τ bix ιe zero add hd hd1 hv bound hw v₀
      (m j) d c w (ιe.symm (.inl ())) hh hiδ hpr φ point isom hpoint hbase pureLabel hpure arch S hne hsz
      accept other H ha hfin hr hm hR' _ hw₀ (le_max_left _ _) (le_max_right _ _) htotal.1 hb
      (hheight F bix label Q (congrArg Prod.fst hQ)) ?_ ?_ ?_
    · intro z b y _
      exact (arithArch N F inferInstance _ y z.embedding).trans (Real.exp_le_exp.mpr hA')
    · intro z x
      simp [markedBad, jointGood, accept, other]
    · intro z x
      simp [markedBad, arch]
  · obtain ⟨_,_,H₁,hpos₁,hN,hf₁,hcost₁⟩ :=
      trueTowerFiniteBare p v₀ C Q.1 pureLabel accept other H B hfin hr
    have h2 : smoothR (m j)^2 ≤ smoothR (m j)^w := pow_le_pow_right₀ hR₁ (le_trans (by decide : 2 ≤ 64*(0+5)+1) hw₁)
    let ok := fun sv : Bool × FinitePlace F => jointGood v₀ (accept true) (other true) sv.2
    refine ⟨pureLabel,ok,arch,S,smoothR (m j)^2,_,H₁,hpure,hne,hsz,
      sq_nonneg _,h2,htotal.1,hb,hheight₀ F bix label le_rfl,?_,hpos₁,hN,?_,hcost₁,?_,?_,?_⟩
    · intro z b y _
      exact (arithArch N F inferInstance 0 y z.embedding).trans (Real.exp_le_exp.mpr hA')
    · exact fun z _ y hy => hf₁ z true y hy
    · intro z x
      simp [markedBad, ok, jointGood, accept, other]
    · intro z x
      simp [markedBad, arch]
    · exact fun z _ y _ => hr z true y trivial

#print axioms towerArithmeticPolyGeometryAll
end Q484.QuantTheta




