import Q484.HeightFull.N7AtlasCoverClasses
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
local notation "L₀" => AlgebraicClosure K
local notation "X₀" => actualArrowTest L₀ A.variety
local notation "p₀" => actualArrowFirst L₀ A.variety

def N7AtlasLocalInput (A : AbelianVariety K) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Module (AlgebraicClosure K) H)
    (_ : FiniteDimensional (AlgebraicClosure K) H),
    Module.finrank (AlgebraicClosure K) H = 1 ∧
    ∃ v : ∀ E : VectorExtension A, (AlgebraicClosure K) →ₗ[AlgebraicClosure K] H,
      ∀ E : VectorExtension A, E.degree = 1 →
      ∃ (U V : A.variety.left.Opens) (_ : U ⊔ V = ⊤)
        (s : bostBaseOpen A.variety U ⟶ E.total) (t : bostBaseOpen A.variety V ⟶ E.total),
        s ≫ E.projection = bostBaseOpenMap A.variety U ∧
        t ≫ E.projection = bostBaseOpenMap A.variety V ∧
        let P := ((actualArrowFirst (AlgebraicClosure K) A.variety)).left ⁻¹ᵁ U
        let Q := ((actualArrowFirst (AlgebraicClosure K) A.variety)).left ⁻¹ᵁ V
        let a := bostBaseOpenLE (actualArrowTest (AlgebraicClosure K) A.variety) (inf_le_left (a := P) (b := Q))
        let b := bostBaseOpenLE (actualArrowTest (AlgebraicClosure K) A.variety) (inf_le_right (a := P) (b := Q))
        let W := bostBaseOpen (actualArrowTest (AlgebraicClosure K) A.variety) (P ⊓ Q)
        let x := bostBaseRestrict (actualArrowTest (AlgebraicClosure K) A.variety) (actualArrowFirst (AlgebraicClosure K) A.variety) U ≫ s
        let y := bostBaseRestrict (actualArrowTest (AlgebraicClosure K) A.variety) (actualArrowFirst (AlgebraicClosure K) A.variety) V ≫ t
        let D : Bool → Over (Spec (.of K)) := fun j => if j then bostBaseOpen (actualArrowTest (AlgebraicClosure K) A.variety) Q else bostBaseOpen (actualArrowTest (AlgebraicClosure K) A.variety) P
        let r : ∀ j, D j ⟶ E.total := fun j => by { cases j <;> first | exact x | exact y }
        let g : ∀ j, D j ⟶ (actualArrowTest (AlgebraicClosure K) A.variety) := fun j => by { cases j <;> first | exact bostBaseOpenMap (actualArrowTest (AlgebraicClosure K) A.variety) P | exact bostBaseOpenMap (actualArrowTest (AlgebraicClosure K) A.variety) Q }
        let σ := fun j => g j ≫ actualArrowSecond (AlgebraicClosure K) A.variety
        ∃ (z : Γ(W.left,⊤)) (δ : Γ(W.left,⊤) →+ H),
          a ≫ x = (b ≫ y) * (E.kernel W (fun _ => z)).toMul ∧
          (∀ q, δ q = 0 → ∃ h k, a.left.appTop h - b.left.appTop k = q) ∧
          (∀ h k, δ (a.left.appTop h - b.left.appTop k) = 0) ∧
          (∀ c, δ (z * (a ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv c)) = v E c) ∧
          ∀ F : VectorExtension A, ∃ (u : ∀ j, D j ⟶ F.total),
            ∀ j, u j ≫ F.projection = r j ≫ E.projection

theorem n7AtlasLocalToCover (data : N7AtlasLocalInput A) : N7AtlasCoverInput A := by
  obtain ⟨H,add,modH,fin,dim,v,charts⟩ := data
  refine ⟨H,add,modH,fin,dim,v,?_⟩
  intro E hd
  obtain ⟨U,V,cov,s,t,hs,ht,rest⟩ := charts E hd
  refine ⟨U,V,cov,s,t,hs,ht,?_⟩
  intro P Q a b W x y D r g σ
  obtain ⟨z,δ,xy,ex,van,sc,targets⟩ := rest
  refine ⟨z,δ,xy,ex,van,sc,?_⟩
  intro F
  obtain ⟨u,hr⟩ := targets F
  have hx : x ≫ E.projection = bostBaseOpenMap X₀ P ≫ p₀ := by
    unfold x
    rw [Category.assoc,hs,bostBaseRestrict_fac]
  have hy : y ≫ E.projection = bostBaseOpenMap X₀ Q ≫ p₀ := by
    unfold y
    rw [Category.assoc,ht,bostBaseRestrict_fac]
  have e : a ≫ bostBaseOpenMap X₀ P = b ≫ bostBaseOpenMap X₀ Q :=
    Over.OverMorphism.ext (isPullback_opens_inf P Q).w
  have eq : (a ≫ u false) ≫ F.projection = (b ≫ u true) ≫ F.projection := by
    rw [Category.assoc,Category.assoc,hr false,hr true]
    change a ≫ x ≫ E.projection = b ≫ y ≫ E.projection
    rw [hx,hy,← Category.assoc a,← Category.assoc b,e]
  have zero : F.project W (Additive.ofMul (a ≫ u false) - Additive.ofMul (b ≫ u true)) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Additive.ofMul eq
  obtain ⟨d,h⟩ := (F.exactness W _).mp zero
  refine ⟨u,d,hr,?_⟩
  rw [h]
  apply Additive.ofMul.injective
  change Additive.ofMul (a ≫ u false) = Additive.ofMul (b ≫ u true) +
    (Additive.ofMul (a ≫ u false) - Additive.ofMul (b ≫ u true))
  abel

#print axioms n7AtlasLocalToCover
end Q484.HeightFull
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option quotPrecheck false
section
open Q484.Height Q484.Height.IntegralTorus Q484.Height.MarkedProjection Q484.Main Q484.Curve
open scoped CategoryTheory.Obj Classical
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective
local notation "ShortX" => (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
local notation "ShortEmb" => (vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

def N7AtlasLocalData : Prop :=
  ∀ [GrpObj ShortX] [IsCommMonObj ShortX] [Smooth (ShortX).hom] [GeometricallyConnected (ShortX).hom],
    let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
    let e : A.variety.left ⟶ space (Fin 3) K := ShortEmb
    letI : IsClosedImmersion e := (vectorCubicClosed _ _).1
    ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ ShortX).left ≫ ShortEmb) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) →

    N6DenseAtlasLaw (A:=A) e (markedShort g₂ g₃) ∧
    N7AtlasLocalInput A


theorem n7AtlasLocalDataCover (data : N7AtlasLocalData g₂ g₃) :
    N7AtlasCoverData g₂ g₃ := by
  unfold N7AtlasCoverData
  intro grp comm sm conn A e org
  obtain ⟨law,classes⟩ := @data grp comm sm conn org
  exact ⟨law,n7AtlasLocalToCover classes⟩
end
end Q484.HeightFull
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
local instance atlasLocalTerminalLabFiniteOrigin : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) atlasLocalTerminalDecidableOrigin {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance atlasLocalTerminalPrimeOrigin (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
theorem n7AtlasLocalSpan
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
      (∀ ell : (markedShort g₂ g₃).IsElliptic, letI := ell; N6MilnePlaneSource g₂ g₃ ∧ N7AtlasLocalData g₂ g₃)) :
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
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex I => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear := by
  refine n7AtlasCoverSpan W p hW regular lattice P free Cp principal scalar unique unif fw
    multiply extension boundary flat ?_
  intro L nf alg gal
  obtain ⟨milne,comp,inv,lower,ext,origin⟩ := inputs L
  refine ⟨milne,comp,inv,lower,ext,?_⟩
  intro ell
  letI := ell
  exact ⟨(origin ell).1,n7AtlasLocalDataCover _ _ (origin ell).2⟩

#print axioms n7AtlasLocalSpan
end Q484.HeightFull
