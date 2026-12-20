import Q484.MixedFull.GridTupleScale
import Q484.MixedFull.TowerArithmeticPolySample
import Q484.MixedFull.TrueOtherRows
import Q484.MixedFull.TrueOtherTotal
import Q484.MixedFull.TrueOtherScale
import Q484.MixedFull.TrueVectorScale
import Q484.MixedFull.MarkedSampleEventually
import Q484.MixedFull.TrueReceiveRows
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
theorem towerArithmeticPolyEventually {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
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
    {m D' : ℕ → ℕ} (scale : PaperScale m D') {k : ℕ} (hk : 0 < k)
    (d c w fieldPower height : ℕ) (t₀ : Fin l) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcount : (Fintype.card T+1)*(2*markedSampleCount n g fieldPower ε) ≤ c)
    (hw₀ : max 41 (d+3) + max 41 (d+3) + 1 ≤ w) (hw₁ : 64*(g+5)+1 ≤ w) :
    ∀ᶠ j in atTop,
    let N := m j ^ k
    let q := ⌊(N:ℝ)^ε⌋₊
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
    (hbase : ∀ t a, φ t (embed t (algebraMap K F a)) = algebraMap K L a)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hpure : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (hip : Function.Injective pureLabel)
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop),
    (∀ w (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
      Fintype.card (Option (Fin n) → Fin n → ZMod N)) →
    (∀ w x, arch w x → rowHeight C Q.1 pureLabel x w.embedding ≤ (N:ℝ)^height) →
    towerArithmetic C bix ιe D p v₀ (m j) d c w label Q ∧
      polyArithmetic C bix p v₀ (m j) c w B label := by
  obtain ⟨Cinc,H,G,_,_,data⟩ := trueOtherRows E f he i C hU count R.1 hn g hg hdim hggk
  obtain ⟨Crec,recv⟩ := trueReceiveRows E f fw i hn g hg hdim
  have top := smooth_top.comp scale.m_top
  have top' := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1:ℝ)<2)).comp top
  have hn' : 0 < n := by omega
  filter_upwards [trueVectorHeightScale E f he i C hU.symm R.1 hsil dim scale k,
    gridTupleScale E f he i C hU.symm hsil dim scale k,
    trueOtherTotal scale k g B, trueOtherScale scale k n g H G,
    scale.m_top.eventually (markedSampleEventually v₀ hn' hk hε hε' g fieldPower Cinc height),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (eventually_ge_atTop ((n+1)*(2*Crec))),
    top.eventually (eventually_ge_atTop 5),top'.eventually (eventually_ge_atTop B),
    top'.eventually (eventually_ge_atTop δ⁻¹),top'.eventually (eventually_ge_atTop (p:ℝ))]
    with j hheight hheight₀ htotal hother hsample hm hsize hR hh hiδ hpr
  intro N q inst hp F nf hF τ Q hQ label hl hi ho bound places Kv embed φ point isom hpoint
    hbase pureLabel hpure hip arch har harch
  let s := ⌈smoothR (m j)^31⌉₊^2
  have hR' : 5 ≤ smoothR (m j) := hR
  have hR₁ : 1 ≤ smoothR (m j) := by linarith
  have hs' : 0 < s := by unfold s; positivity
  let _ : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs'
  obtain ⟨hq,hc,hcg,hinc,hpair,ht,hB⟩ := hsample (F:=F) hF
  obtain ⟨loci,hbad,cert⟩ := data (P:=Fin s) F.val Q.1 pureLabel hip (congrArg Prod.fst hQ) places
  obtain ⟨other,hrare,hfin⟩ := cert (smoothR (m j)^(64*(g+5))) (by rw [Fintype.card_fin]; exact hother)
  obtain ⟨z,hz,hexp⟩ := hs N hp
  obtain ⟨accept,hsample',ha,hr⟩ := recv hdg hp v₀ C Q.1 pureLabel hip R.1
    (congrArg Prod.fst hQ) z.1 (congrArg Prod.fst hz) ep v B (fun j => (hexp j).1)
    bound φ isom hbase
  have hqN : q ≤ N := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    apply Nat.le_of_lt_succ
    apply Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^ε) |>.mpr
    have aux := Real.rpow_le_rpow_of_exponent_le hN hε'
    rw [Real.rpow_one] at aux
    exact aux.trans_lt (by push_cast; linarith)
  have hprod : (n+1)*(2*Crec)*q ≤ N^2 := by
    rw [sq]
    exact Nat.mul_le_mul (hsize.trans (Nat.le_self_pow hk.ne' _)) hqN
  refine towerArithmeticPolySample (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg hp R F expE onto ker
    Q hQ label hl hi ho ep v ww hs ctrl hD τ bix ιe zero add hd hd1 hv bound hw v₀
    (m j) d c w t₀ hh hiδ hpr φ point isom hpoint hbase pureLabel hpure (Fintype.card_fin s)
    loci hbad (markedSampleCount n g fieldPower ε) q hcount hq (by simpa only [Fintype.card_fin] using hc) hcg
    (by simpa only [Fintype.card_fin] using hinc) (by simpa only [Fintype.card_fin] using hpair)
    (by simpa only [Fintype.card_fin] using ht) accept arch other (fun _ => smoothR (m j)^(64*(g+5)))
    ha hr hm hR' _ hw₀ (le_max_left _ _) (le_max_right _ _) htotal.1
    (htotal.2.trans (pow_le_pow_right₀ hR₁ hw₁))
    (hheight F bix label Q (congrArg Prod.fst hQ)) (hheight₀ F bix label le_rfl) (hsample' q hprod) har harch hB hrare hfin

#print axioms towerArithmeticPolyEventually
end Q484.QuantTheta
