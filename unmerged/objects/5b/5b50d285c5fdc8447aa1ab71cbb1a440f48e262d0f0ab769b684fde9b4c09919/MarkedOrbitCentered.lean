import Q484.HeightFull.MarkedOrbitDivision
import Q484.HeightFull.RankArchDivisionCenter
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance orbitCenterLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
local instance orbitCenterProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) orbitCenterDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
include he hs k in
theorem markedOrbitCentered (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (W : WeierstrassCurve.Affine Ω)
    (M : WeierstrassCurve L) [M.IsElliptic] [(markedShort g₂ g₃).IsElliptic]
    (int₁ : IsIntegral ℤ M.a₁) (int₂ : IsIntegral ℤ M.a₂) (int₃ : IsIntegral ℤ M.a₃)
    (int₄ : IsIntegral ℤ M.a₄) (int₆ : IsIntegral ℤ M.a₆)
    (eq₂ : g₂ = M.c₄ / 12) (eq₃ : g₃ = M.c₆ / 216)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (heightNorm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀)
    (l : L →+* Ω) (ml : ((markedShort g₂ g₃).map l).toAffine = W)
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (P : ∀ i, Ku i → A.points) (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    (torus : PairIndex I → Over (Spec (.of L))) [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (torBase : ∀ j, torus j ⟶ A.variety) [∀ j, IsMonHom (torBase j)]
    (G₀ : Over (Spec (.of L))) [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)] [∀ j, IsMonHom (v₀ ≫ Pi.π torus j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)] :
    ∀ (Rstar : schemePoints G (fieldSource L)) (hR : ∀ i, markedGroundMap ((vE ≫ Pi.π (fun _ : I => E.total) i)) Rstar = R i)
    (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (period : PeriodPair) (lat : ∀ z, data.S z = 0 ↔ z ∈ period.lattice)
    (degE : E.degree = 1)
    (family : ∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra
                             MarkedArchClassical E e s c g₂),
    ∀ (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (hproj : proj = (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC))
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = Point.some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply data.S (log a) (log b) (log c)),
    ∀ (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
      (d a : ℕ) (ha : 2 ≤ a) (δ : ℝ) (hδ : 0 < δ) (hle : δ ≤ 1)
      (timeA : ℝ) (idx : Fin d ≃ Col I (PairIndex I))
      (injΛ : Function.Injective data.Λ)
      (projV : ∀ z t, E.project _ (data.expV (z,t)) = data.projC z)
      (originPt : (markedShort g₂ g₃).Point) (horigin : addOrderOf originPt = 0)
      (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
      [GrpObj (Q484.Mixed.schemeTorus L Unit)]
      (torusLaw : Q484.JointCrystal.CurveFieldTorusLaw L)
      (models : ∀ (i : I) (j : Ku i), ActionMilneModel (torBase (labelPair i j)) e (restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)))
      (basePt : ∀ i, φ₀ (markedGroundMap ((vE ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection) Rstar) = points i)
      (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
      (nx₀ : ∀ i, markedX (points i) ≠ 0) (ny₀ : ∀ i, markedY (points i) ≠ 0)
      (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
      (hX : data.X = FW.wp data.periods) (horient : 0 < (data.periods.a / data.periods.b).im)
      (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime)
      (compact : FW.RainerCompact data.periods) (imag : L)
      (himag : algebraMap L ℂ imag = Complex.I)
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] (τK : K →ₐ[L] ℂ)
      [LocallyOfFiniteType G₀.hom] [LocallyOfFiniteType A.variety.hom]
      (axis : (PairIndex I → Additive Kˣ) →+ fieldRows G₀ K)
      (out : fieldRows G₀ K →+ (I → fieldRows A.variety K))
      (haxis : Function.Injective axis) (hout : Function.Surjective out)
      (hex : ∀ y, out y = 0 ↔ ∃ z, axis z = y)
      (D : IntermediateField L K) [FiniteDimensional L D] (T : Finset ℕ)
      (good : ∀ᶠ N in atTop, HasModelsOutside G₀ A.variety N (markedGroundMap r₀ Rstar) axis out T)
      (gal : ∀ (σ : K ≃ₐ[L] K) (z : Kˣ), σ • axis (fun _ => Additive.ofMul z) =
          axis (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z))),
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let proj₀ := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj₀
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)
    let pc := fun i j => mapFieldPoints (L := ℂ) (torBase (labelPair i j))
    ∃ (logF : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ)
      (DF : SigmaExtension ((markedShort g₂ g₃).baseChange ℂ).Point ℂ),
      (∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) ℂ a) ∧
      (∀ a b d, algebraMap ℂ ℂ ((DF.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (logF a) (logF b) (logF d)) ∧
      (∀ a, logF (φ (restrictPoints A.variety (fieldPointArrow L ℂ) a)) = log (φ₀ a)) ∧
      (∀ a, φ (data.projC (logF a)) = a) ∧
    ∃ (κ : ∀ i j, (pc i j).ker ≃+ Additive ℂˣ)
      (sF : ∀ i j, A.pointsOver ℂ → schemePoints (torus (labelPair i j)) (Over.mk (fieldSpecMap L ℂ)))
      (hsF : ∀ i j a, pc i j (sF i j a) = a),
      ∃ (hi : ∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L ℂ Unit (fun _ => a) ≫ (models i j).inc)
      (hμ : ∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change pc i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))),
      (∀ i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap L ℂ) ⟶ vectorOpen A (models i j).Uₐ,
          v ≫ vectorOpenMap A (models i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (models i j) = (sF i j b).toMul) ∧
    let q := fun j : PairIndex I => φ (mark j.val.1 ⟨j.val.2,j.property⟩)
    let z := fun i => log (points i)
    let embed := letI : Algebra K ℂ := τK.toRingHom.toAlgebra
                 letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
                 fun j : PairIndex I => rankArchValueEmbed (L:=K) DF (q j) (torBase j)
                   (κ j.val.1 ⟨j.val.2,j.property⟩) (sF j.val.1 ⟨j.val.2,j.property⟩)
                   (hsF j.val.1 ⟨j.val.2,j.property⟩) φ.toAddMonoidHom (hμ j.val.1 ⟨j.val.2,j.property⟩)
    let R₀ := markedGroundMap r₀ Rstar
    ∀ (t : I → ℂ) (gamma : PairIndex I → ℂ)
      (ht : ∀ i, restrictPoints E.total (fieldPointArrow L ℂ) (R i) = data.expV (z i,t i))
      (lawGamma : ∀ j, Complex.exp (gamma j - t j.val.1 * z j.val.2) = DF.rankArchValue data.S logF (q j)
       (embed j (mapFieldPoints (v₀ ≫ Pi.π torus j) (restrictPoints G₀ (fieldPointArrow L K) R₀))) (z j.val.1)),
    let source := n₀ • Rstar
    let logZ := fun i => n₀ • z i
    let logT := fun i => n₀ • t i
    let central := n₀ • gamma
    let w := max 157 (⌈timeA⌉₊+1) + 7
    let w₀ := twistStoppedVector (fun j : PairIndex I => j.val.1) (fun j => j.val.2) 1
      (twistPeriods data.Λ data.quasi) (twistLiftColumns logZ logT) central 0
    ∃ limit : ℕ, Fintype.card Idx + 15 * ∑ i, Fintype.card (Ku i) ≤ limit ∧
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ {θ : ℝ}, 0 ≤ θ → ∀ᶠ n in atTop,
    let N := m n ^ a
    ∀ [NeZero N] [Nonempty (Fin ⌈(X (m n))^3⌉₊)],
    Function.Surjective (fun a : fieldRows A.variety K => N • a) →
    ∀ _ : killedBy N (fieldRows A.variety K) ≃+ ZMod N × ZMod N,
    ∃ (F : IntermediateField L K) (_ : FiniteDimensional L F) (_ : Normal L F),
    D ≤ F ∧ IsColumnComposite G₀ A.variety N (markedGroundMap r₀ Rstar) D F ∧
    Function.Surjective (torsionProjection N (towerPoints L F K G₀)) ∧
    letI : NumberField F := towerNumberField L F
    (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m n:ℝ)^(a * (labelExponent I + 2) + 1) ∧
    ∃ (σF : F →ₐ[ℚ] ℂ) (ζ : F),
    σF (algebraMap L F imag) = Complex.I ∧ σF ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
    letI : Algebra F ℂ := σF.toRingHom.toAlgebra
    ∃ (_ : IsScalarTower L F ℂ) (_ : ∀ x : F, σF x = τK (algebraMap F K x)),
    let σ := algebraMap L F
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) ((vE ≫ Pi.π (fun _ : I => E.total) i)))
    let pr := fun i j => mapFieldPoints (L:=F) (torBase (labelPair i j))
    let lift := fun i j => mapFieldPoints (L:=F) ((r₀ ≫ v₀ ≫ Pi.π torus (labelPair i j)))
    ∀ (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (cop : ¬ prime ∣ N),
    let inc := fun i j => (models i j).inc
    ∃ (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ),
      (∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L F Unit (fun _ => a) ≫ inc i j) ∧
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    ∀ (heightE C₀ uCost C : ℝ)
    (fw : complexBallApproximation F)
    (hu : ((w+w+50+130:ℕ):ℝ) ≤ uCost)
    (hC₀ : ((w+154+50:ℕ):ℝ) ≤ C₀) (hC : 1 ≤ C),
    ∃ β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N,
    ∃ (Q : Z) (div : N • Q = restrictPoints G (fieldPointArrow L F) source),
    ∃ basis : killedBy N Z ≃+ TorsionCoords I N,
    (∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    (∀ v : ℤ × ℤ, complexPointEmbedding (markedShort g₂ g₃) F (aff (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = uni (data.Λ v / (N:ℂ))) ∧
    (∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) ∧
      ∀ v, (basis v).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j v.val = ((κ i j).symm (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    let act := columnProduct (columnLinear N (restrictPoints G (fieldPointArrow L F) source) Q div
      (fun g : F ≃ₐ[L] F => smul_extendPoints g source) basis) (pureRepresentation N β)
    ModelAt L F a d (m n) ((deg n:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) 1 1 heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ uCost timeA 1 C ⊥ (fun g₁ => orbitGridUnit (N := N) idx (act g₁)) (w₀ ∘ idx) := by
  intro Rstar hR data _ u rep period lat degE family proj hproj affine zeros lg law realize
    place _ _ d a ha δ hδ hle timeA idx injΛ projV originPt horigin compat₀ _ torusLaw models basePt
    n₀ hn₀ nx₀ ny₀ hζ hX horient legendre dlmf compact imag
    himag K _ _ _ _ τK _ _ axis out haxis hout hex D _ T good gal
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  intro moveL proj₀ move uni φ mark pc
  have lift : ∀ a, moveL (u (data.projC (lg a))) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a := by
    rw [hproj] at law
    exact law
  obtain ⟨logF,DF,lawF,realizeF,same,ll,κ,sF,hsF,hi,hμ,chart,ready⟩ :=
    rankArchDivisionCenter K E e he s c g₂ data g₃ u rep extn φ₀ P inj₀ compat₀ sur originPt horigin
      torBase lg realize lift ind labels torusLaw models
  refine ⟨logF,DF,lawF,realizeF,same,ll,κ,sF,hsF,hi,hμ,chart,?_⟩
  intro q z embed R₀ t gamma ht lawGamma source logZ logT central
  obtain ⟨Uₐ,secT,units,hπ,provenance,hunit,branch⟩ :=
    markedOrbitDivision E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp
      W M int₁ int₂ int₃ int₄ int₆ eq₂ eq₃ h hh heightNorm H parallelogram h₀ diff l ml extn φ₀ inj₀ sur points ind P labels
      G torus torBase G₀ u₀ v₀ sq r₀ vE joint Rstar hR data u rep period lat degE family proj hproj affine zeros lg law realize
      place d a ha δ hδ hle timeA idx injΛ projV originPt horigin compat₀ torusLaw models basePt n₀ hn₀
      nx₀ ny₀ hζ hX horient legendre dlmf compact imag himag τK axis out haxis hout hex D T good gal z t ht
  have hb (i : I) : φ₀ (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => A.variety) i) R₀) = points i := by
    have hcomp : r₀ ≫ u₀ ≫ Pi.π (fun _ : I => A.variety) i =
        (vE ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection := by
      rw [← Category.assoc,joint.w,Category.assoc,Pi.lift_comp_π,Category.assoc]
    refine Eq.trans ?_ (basePt i)
    apply congrArg φ₀
    apply (Additive.toMul.injective)
    change (Rstar.toMul ≫ r₀) ≫ (u₀ ≫ Pi.π (fun _ : I => A.variety) i) =
      Rstar.toMul ≫ ((vE ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection)
    rw [Category.assoc,hcomp]
  have key := ready Rstar R₀ r₀ rfl u₀ v₀ sq
    (fun i => (vE ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection) basePt hb n₀ hn₀ Uₐ secT units hπ provenance hunit t gamma lawGamma
  exact branch central key

#print axioms markedOrbitCentered
end Q484.HeightFull
