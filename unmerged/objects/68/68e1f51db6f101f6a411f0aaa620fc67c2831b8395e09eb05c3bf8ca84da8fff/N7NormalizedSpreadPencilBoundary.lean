import Q484.HeightFull.N6OriginData
import Q484.HeightFull.N7NormalizedColumns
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
local instance normalizedN7n6PencilBoundaryN6LabFiniteOrigin : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) normalizedN7n6PencilBoundaryN6DecidableOrigin {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance normalizedN7n6PencilBoundaryN6PrimeOrigin (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem n7NormalizedPencilBoundaryN6
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (regular : rankProjectiveRegularAddition)
    (lattice : entry75LatticeExistence)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (mw : Module.Basis I ℤ
      ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (hp : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (P i) = mw i)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (principal : PicIdealPrincipalExtension)
    (scalar : RankMilneScalarSource picMilneTranslatedRegular)
    (unique : RankMilneLatticeUnique) (unif : entry75ShortUniformization)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (multiply : ActionRankMilneMultiplication)
    (complete geodesic : Set Q484.Spectral.ImageTarget)
    (extension : Q484.Spectral.n6SpectralExtension complete geodesic)
    (cat : ∀ T ∈ geodesic, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2)

    (data : ∀ T ∈ geodesic, Q484.Spectral.PositivePlacementData T)
    (boundary : Q484.Spectral.n6BoundaryIntegral complete)
    (plane : N6Plane)
    (sources : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      ActualPolarCube g₂ g₃ ∧
      ActionComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankSpread L ∧
      N6OriginData g₂ g₃) :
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
      (     letI grp := rankStandardTopologyGroup W p rfl (rankAdditionOfRegular regular W p hW)
            letI compact := rankStandardTopologyCompact W p hW
            letI sep := rankStandardTopology W p rfl
            let G := (W.map (Int.castRingHom ℚ)).Point
            let φ := rankFineNatural p.val ((rankFineLimitMap p.val (bernardiFibre W p)).comp (bernardiActualPoint W p.val))
            ∃ B : (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] ℚ_[p.val],
              (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
              ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B x.val y.val = 0) → x = 0) ∧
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
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex I => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear ∧
        ∃ basis : Module.Basis I ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G),
          (∀ i, basis i = (1 : ℚ_[p.val]) ⊗ₜ[ℤ] P i) ∧
          let M := LinearMap.BilinForm.toMatrix basis B
          let v := fun i => linear (basis i)
          let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
          (∀ s : Bool → ℚ_[p.val], (∀ c : ℚ_[p.val], s false - c * s true =
            (M + c • Matrix.vecMulVec v v).det) ↔ s = r) ∧
          AlgebraicIndependent F (fun i => algebraMap ℚ_[p.val] T (r i)) ∧
          Transcendental F (algebraMap ℚ_[p.val] T (r false / r true)) ∧
          ∀ c : ℚ_[p.val], ¬ (B + c • linear.smulRight linear).Nondegenerate ↔
            c = r false / r true := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  obtain ⟨basis,hb,free⟩ := rankPositiveBasis ℚ_[p.val] mw P hp
  obtain ⟨T,ht,hord,f,hf⟩ := plane.both
  have pos : 0 < T.dist (f (0,0)) (f (1,0)) := by
    rw [hf]
    norm_num [Q484.Spectral.cartesianLength]
  have ord : geodesic ⊆ Q484.OneEquation.ordinaryTargets := by
    intro U hu
    obtain ⟨m,hcomplete,hne,metric,geo⟩ := cat U hu
    exact ⟨(data U hu).ordinary (Q484.Spectral.positivePlacementSystems ht _ _ pos),
      Q484.Unnumbered.planeExtensionN6 U metric (Q484.Unnumbered.catPlaneN6 geo)⟩
  obtain ⟨flux,seed⟩ := Q484.Spectral.spectralInputs_of_unit geodesic ord
    (Q484.Spectral.n6FluxExtension complete geodesic extension (Q484.Spectral.n6FluxBoundary boundary)) ⟨T,hord,f,hf⟩
  have src := n7NormalizedColumns W p hW (rankAdditionOfRegular regular) Q484.Height.rankLongPure lattice P free Cp
    (picMilneReal principal scalar lattice unif unique) unif fw multiply flux seed
    (fun L _ _ _ => ⟨actualPicSource _ _ (sources L).1,(sources L).2⟩)
  obtain ⟨e,he,headd,R,d,q,l,h,hq,hl,hn,hu,hL,hk,B,linear,hB,hlin,result⟩ := src
  refine ⟨e,he,headd,R,d,q,l,h,hq,hl,hn,hu,hL,?_,hk,B,linear,hB,hlin,?_⟩
  · classical
    have topology : ∀ q, top q = rankProjectiveTopology W q := fun _ => rfl
    letI grp : ∀ q, IsTopologicalAddGroup (bernardiFibre W q) :=
      fun q => rankStandardTopologyGroup W q rfl (rankAdditionOfRegular regular W q hW)
    letI compact : ∀ q, CompactSpace (bernardiFibre W q) :=
      fun q => rankStandardTopologyCompact W q hW
    letI sep : ∀ q, TotallySeparatedSpace (bernardiFibre W q) :=
      fun q => rankStandardTopology W q rfl
    obtain ⟨log,cont,left,eq⟩ := hL
    letI : Module.Finite ℤ (W.map (Int.castRingHom ℚ)).Point :=
      Module.Finite.iff_addGroup_fg.mpr inferInstance
    letI : Finite (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point) :=
      Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    have hi := (result (T := ℚ_[p.val]) (F := ℚ)).1
    let i₀ := Classical.arbitrary I
    let reindex : Option {i : I // i ≠ i₀} ≃ I := {
      toFun := fun i => i.elim i₀ Subtype.val
      invFun := fun i => if h : i ≠ i₀ then some ⟨i,h⟩ else none
      left_inv := by
        rintro (_ | ⟨i,hi⟩)
        · simp
        · simp [hi]
      right_inv := by
        intro i
        by_cases hi : i ≠ i₀
        · simp [hi]
        · simp [not_ne_iff.mp hi] }
    obtain ⟨B,h',entries,hxy,hj⟩ := rankFineEntriesEquiv P q hn hi reindex
    let basis' := mw.reindex reindex.symm
    have hp' (i) : (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ ((P ∘ reindex) i) = basis' i := by
      simpa only [Function.comp_apply,basis',Module.Basis.reindex_apply,Equiv.symm_symm] using hp (reindex i)
    obtain ⟨D,ef,_,nd⟩ := rankFineTensorJoint p.val basis' (P ∘ reindex) hp' (bernardiActualPoint W p.val)
      (bernardiActualPoint_injective W p.val) e log cont he left q eq B h' entries hj
    have heq := rankFineTensorHeight p.val basis' (P ∘ reindex) hp' hn B
      (fun i k => (entries i k).trans (hxy i k)) D ef
    exact ⟨rankFineTensorForm p.val B D,heq,nd⟩
  intro T F _ _ _ _ _ _ _ _
  have joint := result (T:=T) (F:=F)
  refine ⟨joint.1,joint.2,basis,hb,?_⟩
  exact rank65PencilOfJoint P q h B linear hB hlin hn.polar.1 joint.1 basis hb

#print axioms n7NormalizedPencilBoundaryN6
end Q484.HeightFull






