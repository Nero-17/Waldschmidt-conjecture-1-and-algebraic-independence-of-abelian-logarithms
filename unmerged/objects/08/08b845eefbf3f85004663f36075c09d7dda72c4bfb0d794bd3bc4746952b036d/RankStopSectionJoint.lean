import Q484.HeightFull.RankStopSectionJointSpec
import Q484.HeightFull.RankStopSectionFW
import Q484.HeightFull.RankStopSectionRows
import Q484.HeightFull.RankStopSectionDoubleGrid
import Q484.HeightFull.RankStopTowerUniform
import Q484.HeightFull.RankStopSectionGen
import Q484.HeightFull.RankStopSectionLetter
import Q484.HeightFull.RankStopSectionEndpoint
import Q484.SignedFull.DirectPsiRankStopWindow
import Q484.Scales.IdentityScale
namespace Q484.Height
open Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.FourierCut

open Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch
local instance sectionJointLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.HeightFull.MarkedArchClassical Q484.ChartPhysical Q484.AddSection Q484.AddGraph
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 420000
set_option diagnostics true
set_option diagnostics.threshold 2000
private theorem joinSectionCosts {A : Type} {P R S T V W X Y : A → ℕ → ℕ → ℝ → Prop}
    (analytic : ∃ z i j a, P z i j a ∧ R z i j a ∧ S z i j a ∧ T z i j a ∧ V z i j a ∧ W z i j a ∧ Y z i j a)
    (price : ∀ z i j a, P z i j a → R z i j a → S z i j a → T z i j a → V z i j a → W z i j a → X z i j a) :
    ∃ z i j a, P z i j a ∧ R z i j a ∧ S z i j a ∧ T z i j a ∧ V z i j a ∧ W z i j a ∧ X z i j a ∧ Y z i j a := by
  obtain ⟨z,i,j,a,p,r,s,t,v,w,y⟩ := analytic
  exact ⟨z,i,j,a,p,r,s,t,v,w,price z i j a p r s t v w,y⟩

theorem rankStopSectionJoint {K : Type} [Field K] [NumberField K]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Algebra K ℂ] {Ab : AbelianVariety K}
    {Ext : VectorExtension Ab} {emb : Ab.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion emb]
    {sec : ∀ i, standardObject Ab emb i ⟶ Ext.total} {c g₂ : K}
    (data : MarkedArchClassical Ext emb sec c g₂)
    (wp : data.X = FW.wp data.periods) (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods)
    (hΩ : (twistPeriods data.Λ data.quasi).det = twistTau)
    (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I J)
    (E₀ : EllipticChart L₀) (hS : E₀.S = data.S) (hX : E₀.X = data.X)
    (hY : E₀.Y = data.Y) (hz : E₀.ζ = data.ζ)
    
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (exp : ℂ →+ G) (exactness : ∀ v, exp v = 0 ↔ ∃ z, data.Λ z = v)
    (P₁ : I → H) (free : LinearIndependent ℤ P₁)
    (f : H →+ G) (inj : Function.Injective f)
    (markEq : ∀ i (j : upperMarks i), exp (E₀.q (.inl i) j) = f (P₁ j.val))
    (t : I → K) (imag : K)
    (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ) (ha : 125 ≤ a) (hb : 157 ≤ b) :
    ∃ c : ℕ, extra ≤ c ∧ rankStopSectionJointSpec q place data n ix E₀ exp t imag eF b a BF r ε extra c := by
  have h34 : 34 ≤ b := by omega
  have h51 : 51 ≤ b := by omega
  have hr2 : 2 ≤ 2*r := by omega
  refine (rankStopSectionRows q place n g₂ t ix eF b a BF hr hε hε' extra ha h34).imp fun c hc => ⟨hc.1,?_⟩
  unfold rankStopSectionJointSpec
  intro bb γ₀ seq Δ scale C hC
  filter_upwards [hc.2 scale C hC,scale.m_top.eventually (rankStopSectionFW data wp dlmf compact hΩ n hn ix E₀ hS hX hY hz bb γ₀ exp exactness P₁ free f inj markEq t imag (2*r) 2 154 b hr2 le_rfl le_rfl hb h51)] with i rowCost analytic
  intro m N R Y q₁ _ F _ _ _ _ hfield recv E _ _ _ _ M _ _
    W base marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis β₁ row root
    periods g Y₀ τ₀ c₀ vec gen ok₀ u₀ tor₀ geo hii hroot h₂ ht e lift centerLine s pts ok Z mat joint
  have package := rowCost (F:=F) hfield M W base marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis β₁ row root (fun _ => E₀) (twistPeriods data.Λ data.quasi) (twistPeriods data.Λ data.quasi) bb γ₀ periods g Y₀ imag τ₀ geo hii
  have hz₀ (i : I) (j : upperMarks i) : (gridAffineX W (φ (mark i j)))⁻¹ = c₀ j.val := by rw [hv]
  refine joint.elim (fun inc maps => ?_)
  have result := analytic F τ₀.toRingHom (root 1) hroot hii h₂ ht W base mark φ vec tor P₀ Q hQ basis β₁ c₀ hz₀ gen package.1 package.2.1 package.2.2.1
    ⟨inc,maps.1,maps.2,rankStopSectionDoubleGrid ix E₀ (twistPeriods data.Λ data.quasi) bb γ₀ W base mark φ vec tor P₀ Q hQ basis β₁ periods imag g Y₀ τ₀ geo.1⟩
  exact joinSectionCosts result package.2.2.2
#print axioms rankStopSectionJoint
end Q484.Height
