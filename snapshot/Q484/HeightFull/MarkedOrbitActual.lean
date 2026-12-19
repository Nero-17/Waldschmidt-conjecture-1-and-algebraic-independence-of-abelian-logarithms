import Q484.HeightFull.MarkedOrbitGround
import Q484.HeightFull.MarkedOrbitIdentify
import Q484.HeightFull.MarkedOrbitReadBase
import Q484.HeightFull.RankArchChosenActual
import Q484.HeightFull.RankArchChosenSection
import Q484.HeightFull.RankStopGroundTail
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance orbitActualLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
local instance orbitActualProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) orbitActualDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
include he hs k in
theorem markedOrbitActual (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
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
    ∀ (data : MarkedArchClassical E e s c g₂)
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
      (nx₀ : ∀ i, markedX (points i) ≠ 0) (ny₀ : ∀ i, markedY (points i) ≠ 0)
      (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
      (hX : data.X = FW.wp data.periods) (horient : 0 < (data.periods.a / data.periods.b).im)
      (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime)
      (compact : FW.RainerCompact data.periods) (imag : L)
      (himag : algebraMap L ℂ imag = Complex.I)
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      [LocallyOfFiniteType G₀.hom] [LocallyOfFiniteType A.variety.hom]
      (D : IntermediateField L K) [FiniteDimensional L D]
      (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)),
    letI : Algebra K ℂ := τK.toRingHom.toAlgebra
    letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
    ∃ identify : A.pointsOver K ≃+ ((markedShort g₂ g₃).baseChange K).Point,
      (∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) ∧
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
      (∀ i j b, b ≠ 0 → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap L ℂ) ⟶ vectorOpen A (models i j).Uₐ,
          v ≫ vectorOpenMap A (models i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (models i j) = (sF i j b).toMul) ∧
    let q := fun j : PairIndex I => φ (mark j.val.1 ⟨j.val.2,j.property⟩)
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm
    let exp := ψ.toAddMonoidHom.comp (φ.toAddMonoidHom.comp data.projC)
    let embL := complexPointEmbedding (markedShort g₂ g₃) K
    let logL := fun a => logF (ψ.symm (embL a))
    let z := fun j : PairIndex I => logL (weierstrassBasePoint (markedShort g₂ g₃) K (points j.val.2))
    let r := fun j : PairIndex I => mark j.val.1 ⟨j.val.2,j.property⟩
    let model := fun j : PairIndex I => models j.val.1 ⟨j.val.2,j.property⟩
    let embed := fun j : PairIndex I => rankArchValueEmbed (L:=K) DF (q j) (torBase j)
      (κ j.val.1 ⟨j.val.2,j.property⟩) (sF j.val.1 ⟨j.val.2,j.property⟩)
      (hsF j.val.1 ⟨j.val.2,j.property⟩) φ.toAddMonoidHom (hμ j.val.1 ⟨j.val.2,j.property⟩)
    let baseC := fun j => ψ.toAddMonoidHom.comp (DF.projection (q j))
    let value := fun j => DF.rankArchValue data.S logF (q j)
    let bad := fun j => rankArchChosenBad identify (r j)
    (∀ a, exp (logL a) = embL a) ∧
    (∀ a, logL (weierstrassBasePoint (markedShort g₂ g₃) K a) = log a) ∧
    (∀ w, exp w = 0 ↔ ∃ a, data.Λ a = w) ∧
    (∀ j, Function.Surjective (baseC j)) ∧
    (∀ j y, baseC j (embed j y) = embL (identify (mapFieldPoints (torBase j) y))) ∧
    (∀ j, value j 0 0 = 1) ∧
    (∀ j y w, exp w = baseC j y → value j y w ≠ 0) ∧
    (∀ j y w, exp w = baseC j y →
      ∀ a, value j y (w + data.Λ a) = value j y w * Complex.exp (-(data.quasi a * z j))) ∧
    (∀ j (a : Additive Kˣ), value j (embed j (Additive.ofMul (unitPoint L K Unit (fun _ => a) ≫ (model j).inc))) 0 =
      algebraMap K ℂ (a.toMul : K)) ∧
    (∀ (_ : PairIndex I) (_ : ℂ), Differentiable ℂ (fun _ : ℂ => (1 : ℂ))) ∧
    (∀ j y x v w, exp v = baseC j y → exp w = baseC j x →
      value j (y+x) (v+w) = value j y v * value j x w * 1) ∧
    (∀ j, (bad j).Finite) ∧
    (∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ,
      identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ)) = a) ∧
    (∀ j (u : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ) w,
      identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ)) ∉ bad j →
      exp w = embL (identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ))) →
      value j (embed j (Additive.ofMul (u ≫ actionMilneSection (model j)))) w = sigmaInverse data.S w (z j)) ∧
    let zC := fun i => logL (weierstrassBasePoint (markedShort g₂ g₃) K (points i))
    let t := fun i => data.ζ (zC i) - 1 / (-2 * data.X (zC i) / data.Y (zC i))
    ∀ (R₀ : schemePoints G₀ (fieldSource L))
      (projStar : (fun i => identify (mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) i)
        (restrictPoints G₀ (fieldPointArrow L K) R₀))) =
        fun i => weierstrassBasePoint (markedShort g₂ g₃) K (points i)),
    ∃ Rstar : schemePoints G (fieldSource L), markedGroundMap r₀ Rstar = R₀ ∧
    ∀ (n₀ : ℕ) (hn₀ : 2 ≤ n₀) (gamma : PairIndex I → ℂ)
      (lawGamma : ∀ j, Complex.exp (gamma j - t j.val.1 * zC j.val.2) = value j
       (embed j (mapFieldPoints (v₀ ≫ Pi.π torus j) (restrictPoints G₀ (fieldPointArrow L K) R₀))) (zC j.val.1))
      (axis : (PairIndex I → Additive Kˣ) →+ fieldRows G₀ K)
      (out : fieldRows G₀ K →+ (I → fieldRows A.variety K))
      (haxis : Function.Injective axis) (hout : Function.Surjective out)
      (hex : ∀ y, out y = 0 ↔ ∃ z, axis z = y)
      (T : Finset ℕ)
      (good : ∀ᶠ N in atTop, HasModelsOutside G₀ A.variety N R₀ axis out T)
      (gal : ∀ (σ : K ≃ₐ[L] K) (z : Kˣ), σ • axis (fun _ => Additive.ofMul z) =
          axis (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z))),
    let logZ := fun i => n₀ • zC i
    let logT := fun i => n₀ • t i
    let central := n₀ • gamma
    let w₀ := twistStoppedVector (fun j : PairIndex I => j.val.1) (fun j => j.val.2) 1
      (twistPeriods data.Λ data.quasi) (twistLiftColumns logZ logT) central 0
    rankStopGroundTail E e g₂ g₃ prime Cp φ₀ G torus torBase G₀ v₀ r₀ vE
      Rstar n₀ place d a timeA idx proj data.Λ imag D (fun j => (model j).inc) w₀ := by
  intro data _ u rep period lat degE family proj hproj affine zeros lg law realize
    place _ _ d a ha δ hδ hle timeA idx injΛ projV originPt horigin compat₀ _ torusLaw models
    nx₀ ny₀ hζ hX horient legendre dlmf compact imag
    himag K _ _ _ _ _ τK _ _ D _ image
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  obtain ⟨identify,compatF⟩ := markedOrbitIdentify (A:=A) (F:=K) e g₂ g₃ he image u rep
  refine ⟨identify,compatF,?_⟩
  intro moveL proj₀ move uni φ mark pc
  obtain ⟨logF,DF,lawF,realizeF,same,ll,κ,sF,hsF,hi,hμ,chart,run⟩ :=
    markedOrbitGround E e he s hs k c hc A₀ hmodel g₂ g₃ prime Cp
      W M int₁ int₂ int₃ int₄ int₆ eq₂ eq₃ h hh heightNorm H parallelogram h₀ diff l ml extn φ₀ inj₀ sur points ind P labels
      G torus torBase G₀ u₀ v₀ sq r₀ vE joint data u rep period lat degE family proj hproj affine zeros lg law realize
      place d a ha δ hδ hle timeA idx injΛ projV originPt horigin compat₀ torusLaw models
      nx₀ ny₀ hζ hX horient legendre dlmf compact imag himag τK D
  refine ⟨logF,DF,lawF,realizeF,same,ll,κ,sF,hsF,hi,hμ,chart,?_⟩
  intro q ψ exp embL logL z r model embed baseC value bad
  obtain ⟨law',ground,exactness,ontoC,compat,unit,nz,shift,axis₀,smooth,mulValue,fin,cover,formulaAt⟩ :=
    rankArchChosenActual K E e he s c g₂ data g₃ u rep φ₀ P inj₀ compat₀ sur torBase lg labels
      identify compatF models logF DF realizeF same ll κ sF hsF hi hμ (fun i j b nz _ neg => chart i j b nz neg)
  refine ⟨law',ground,exactness,ontoC,compat,unit,nz,shift,axis₀,smooth,mulValue,fin,cover,formulaAt,?_⟩
  intro zC t R₀ projStar
  have hb := fun i => markedOrbitReadBase (A:=A) (F:=K) e g₂ g₃ u rep identify compatF φ₀ inj₀ compat₀
    (u₀ ≫ Pi.π (fun _ : I => A.variety) i) R₀ (points i) (congrFun projStar i)
  obtain ⟨Rstar,hr,stage⟩ := run R₀ hb
  refine ⟨Rstar,hr,?_⟩
  subst R₀
  intro n₀ hn₀ gamma lawGamma axis out haxis hout hex T good gal
  have hz : zC = fun i => lg (points i) := funext (fun i => ground (points i))
  dsimp only [t] at lawGamma ⊢
  rw [hz] at lawGamma ⊢
  obtain ⟨limit,_,supply⟩ := stage n₀ hn₀ gamma lawGamma axis out haxis hout hex T good gal
  exact ⟨limit,supply⟩

#print axioms markedOrbitActual
end Q484.HeightFull
