import Q484.HeightFull.N7RawSameSpan
import Q484.HeightFull.N7RawSamePencil
import Q484.HeightFull.N7NormalizedColumns
import Q484.HeightFull.N6RawOrigin
import Q484.HeightFull.N6OriginCanonicalPencil
import Q484.HeightFull.RankRegulatorStatement
import Q484.HeightFull.N6OriginData
import Q484.HeightFull.N6OriginGeometricSources
import Q484.HeightFull.N6OriginPencilShared
import Q484.HeightFull.N6PencilShared
import Q484.HeightFull.N6GeometricSources
import Q484.Spectral.N6CanonicalExtension
import Q484.HeightFull.N6SpreadPencilBoundary
import Q484.HeightFull.N6PlanePullback
import Q484.Spectral.N6SharedBoundary
import Q484.HeightFull.N6FluxExtension
import Q484.Unnumbered.CatPlaneN6
import Q484.HeightFull.N6Plane
import Q484.Spectral.N6FluxBoundary
import Q484.HeightFull.N6SpreadColumnsActual
import Q484.HeightFull.Rank64Fine
import Q484.Spectral.UnitTerminalFlux
import Q484.HeightFull.RankPositiveBasis
import Q484.HeightFull.ActualRank63Columns
import Q484.HeightFull.Rank65PencilOfJoint
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency true

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I]

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance rawSameSpann7AnyRawSpanLabFiniteOrigin : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
local notation "Ku" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
open Q484.Main Q484.Curve
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
open Q484.Signed Q484.Stopping Q484.QuantTheta Q484.Perimeter IsLocalRing
open scoped CategoryTheory.Obj
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) rawSameSpann7AnyRawSpanDecidableOrigin {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance rawSameSpann7AnyRawSpanPrimeOrigin (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
attribute [local instance] Q484.JointCrystal.WindowTorus.group
variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
local notation "g₂W" => (algebraMap ℚ L ((W.c₄ : ℚ)/12))
local notation "g₃W" => (algebraMap ℚ L ((W.c₆ : ℚ)/216))
local notation "SW" => (markedShort g₂W g₃W)

open Q484.Height.MarkedUnit Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData Q484.HeightComplex
open Q484.Curve Q484.Division
open scoped NumberField

open scoped TensorProduct
open Q484.Scales Q484.Mixed Topology
open Q484.JointCrystal
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option synthInstance.maxHeartbeats 350000

open Q484.MovingCompare
local notation "Wp" => WeierstrassCurve.map W (Int.castRingHom ℚ_[p.val])
open MvPolynomial
local notation "Kbar" => AlgebraicClosure ℚ
include hW in
theorem n7AnyRawSpan
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (regular : rankProjectiveRegularAddition)
    (lattice : entry75LatticeExistence)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (principal : PicIdealPrincipalExtension)
    (scalar : RankMilneScalarSource picMilneTranslatedRegular)
    (unique : RankMilneLatticeUnique) (unif : entry75ShortUniformization)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (multiply : ActionRankMilneMultiplication)
    (extension : Q484.Spectral.n6InjectiveExtension)
    (boundary : Q484.Spectral.n6PricedBoundary Q484.Spectral.n6CompleteTargets)
    (flat : ∃ T ∈ Q484.Spectral.n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = Q484.Spectral.cartesianLength x y)
    (inputs : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      (∀ C : AbelianVariety L, PicIdealMilne65 C) ∧ 
      N6MilneComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧
      N6RawSameOrigin g₂ g₃) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    ∃ e : ℚ_[p.val] → bernardiFibre W p, Filter.map e (𝓝 0) = 𝓝 0 ∧
    (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2) ∧
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      (∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
        (∀ᶠ u in 𝓝 0, L (e u) = u) ∧ q = L.comp (bernardiActualPoint W p.val)) ∧
      (∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      let s := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let t := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        (q (m • P i)) - 1 / (s (m • P i) : ℚ_[p.val])
      let σ := bernardiSum (R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12))
      let g := bernardiGridMark (bernardiUpperLog l) bernardiX (σ ∘ q) q P m t
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (algebraMap ℚ_[p.val] T ∘ Sum.elim
          (Sum.elim (fun i => q (m • P i)) t) g)) ∧
      let G := (W.map (Int.castRingHom ℚ)).Point
      ∃ (B : LinearMap.BilinForm ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G))
        (linear : (ℚ_[p.val] ⊗[ℤ] G) →ₗ[ℚ_[p.val]] ℚ_[p.val]),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        (        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex I => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear) ∧
        ∀ {J : Type} [Fintype J] [LinearOrder J] [Nonempty J] (u : J ↪ I),
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P (u i))))
          (fun z : PairIndex J => algebraMap ℚ_[p.val] T
            (heightPolar h (P (u z.val.1)) (P (u z.val.2))))) ∧
        RankSpanStatement (F:=F) (T:=T) (P ∘ u) q B linear := by
  obtain ⟨e,he,ha,R,d,q,l,h,hq,hl,hh,hu,hL,hk,B,linear,hB,hlinear,result⟩ :=
    n7RawSameSpan W p hW regular lattice P free Cp principal scalar unique unif fw
      multiply extension boundary flat inputs
  refine ⟨e,he,ha,R,d,q,l,h,hq,hl,hh,hu,hL,hk,B,linear,hB,hlinear,?_⟩
  intro T F _ _ _ _ _ _ _ _
  refine ⟨result (T:=T) (F:=F),?_⟩
  intro J _ _ _ u
  have independent := (result (T:=T) (F:=F)).1
  let pairs : PairIndex J → PairIndex I := fun z =>
    ⟨(min (u z.val.1) (u z.val.2), max (u z.val.1) (u z.val.2)), min_le_max⟩
  have hpairs : Function.Injective pairs := by
    intro a b hab
    have h₁ := congrArg (fun z : PairIndex I => z.val.1) hab
    have h₂ := congrArg (fun z : PairIndex I => z.val.2) hab
    change min (u a.val.1) (u a.val.2) = min (u b.val.1) (u b.val.2) at h₁
    change max (u a.val.1) (u a.val.2) = max (u b.val.1) (u b.val.2) at h₂
    apply Subtype.ext
    rcases le_total (u a.val.1) (u a.val.2) with ha | ha <;>
      rcases le_total (u b.val.1) (u b.val.2) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb] at h₁
      rw [max_eq_right ha, max_eq_right hb] at h₂
      exact Prod.ext (u.injective h₁) (u.injective h₂)
    · rw [min_eq_left ha, min_eq_right hb] at h₁
      rw [max_eq_right ha, max_eq_left hb] at h₂
      have e₁ := u.injective h₁
      have e₂ := u.injective h₂
      have e : a.val.1 = a.val.2 :=
        le_antisymm a.property (by rw [e₁, e₂]; exact b.property)
      exact Prod.ext (e.trans e₂) (e.symm.trans e₁)
    · rw [min_eq_right ha, min_eq_left hb] at h₁
      rw [max_eq_left ha, max_eq_right hb] at h₂
      have e₁ := u.injective h₁
      have e₂ := u.injective h₂
      have e : a.val.1 = a.val.2 :=
        le_antisymm a.property (by rw [e₁, e₂]; exact b.property)
      exact Prod.ext (e.trans e₁) (e.symm.trans e₂)
    · rw [min_eq_right ha, min_eq_right hb] at h₁
      rw [max_eq_left ha, max_eq_left hb] at h₂
      exact Prod.ext (u.injective h₂) (u.injective h₁)
  have hinj : Function.Injective (Sum.map (fun j : J => u j) pairs) :=
    Sum.map_injective.mpr ⟨u.injective, hpairs⟩
  have independentSub := independent.comp _ hinj
  have subInd : AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P (u i))))
          (fun z : PairIndex J => algebraMap ℚ_[p.val] T
            (heightPolar h (P (u z.val.1)) (P (u z.val.2))))) := by
    convert independentSub using 1
    funext z
    cases z with
    | inl j => rfl
    | inr z =>
      change algebraMap ℚ_[p.val] T (heightPolar h (P (u z.val.1)) (P (u z.val.2))) =
        algebraMap ℚ_[p.val] T (heightPolar h (P (min (u z.val.1) (u z.val.2)))
          (P (max (u z.val.1) (u z.val.2))))
      rcases le_total (u z.val.1) (u z.val.2) with hz | hz
      · rw [min_eq_left hz, max_eq_right hz]
      · rw [min_eq_right hz, max_eq_left hz]
        congr 1
        unfold heightPolar
        rw [add_comm (P (u z.val.1)) (P (u z.val.2))]
        ring
  refine ⟨subInd,?_⟩
  unfold RankSpanStatement
  intro J' _ _ _ pivot
  exact rankFineRestrictionSpan (P ∘ u) (heightPolar h) q hh.polar.1 subInd pivot
    (fun i => (1 : ℚ_[p.val]) ⊗ₜ[ℤ] P (u i)) B linear
    (fun i j => hB (P (u i)) (P (u j))) (fun i => hlinear (P (u i)))
#print axioms n7AnyRawSpan
end Q484.HeightFull



