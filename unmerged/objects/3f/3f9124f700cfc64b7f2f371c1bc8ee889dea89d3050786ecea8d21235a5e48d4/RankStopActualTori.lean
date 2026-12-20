import Q484.HeightFull.RankStopActualMilne
import Q484.HeightFull.RankStopSectionRoots
import Q484.HeightFull.ActionPolarSupply
import Q484.HeightFull.RankStopActualPull
import Q484.HeightFull.ActionPolarLabelChoice
import Q484.HeightFull.ActionRankSingleFinite
import Q484.HeightFull.ActionProductFinite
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
local instance actualToriLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
local instance actualToriProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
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
noncomputable local instance (priority := high) actualToriDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
include he hs k in
theorem rankStopActualTori (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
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
    :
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
      (d order : ℕ) (hr₀ : 0 < order) 
      (idx : Fin d ≃ Col I (PairIndex I))
      (injΛ : Function.Injective data.Λ)
      (projV : ∀ z t, E.project _ (data.expV (z,t)) = data.projC z)
      (originPt : (markedShort g₂ g₃).Point) (horigin : addOrderOf originPt = 0)
      (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
      [GrpObj (Q484.Mixed.schemeTorus L Unit)]
      (torusLaw : Q484.JointCrystal.CurveFieldTorusLaw L)
      (lines : ∀ x : A.points, x ≠ 0 →
        ∃ (T : Over (Spec (.of L))) (_ : GrpObj T) (_ : IsCommMonObj T)
          (πT : T ⟶ A.variety) (_ : IsMonHom πT), Nonempty (ActionPolarLine πT e (-g₃/4) x))
      (nx₀ : ∀ i, markedX (points i) ≠ 0) (ny₀ : ∀ i, markedY (points i) ≠ 0)
      (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
      (hX : data.X = FW.wp data.periods) (horient : 0 < (data.periods.a / data.periods.b).im)
      (dlmf : DlmfZetaPrime)
      (compact : FW.RainerCompact data.periods) (hI : ∃ y : L, y^2 = -1)
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
      (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)),
    let P := fun (_i : I) (j : Ku _i) => Function.surjInv sur (points j.val)
    ∃ (torus : PairIndex I → Over (Spec (.of L))) (_ : ∀ j, GrpObj (torus j))
      (_ : ∀ j, IsCommMonObj (torus j)) (torBase : ∀ j, torus j ⟶ A.variety)
      (_ : ∀ j, IsMonHom (torBase j))
      (polarData : ∀ (i : I) (j : Ku i), ActionPolarSource (torBase (labelPair i j)) e (-g₃/4) (P i j))
      (G₀ : Over (Spec (.of L))) (_ : GrpObj G₀) (_ : IsCommMonObj G₀)
      (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
      (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
      (_ : ∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)) (_ : ∀ j, IsMonHom (v₀ ≫ Pi.π torus j))
      (_ : LocallyOfFiniteType G₀.hom),
    ∃ models : ∀ (i : I) (j : Ku i), ActionMilneModel (torBase (labelPair i j)) e (restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)),
      (∀ i j, (models i j).inc = (polarData i j).inc ∧ (models i j).Uₐ = actionPolarU A (P i j)) ∧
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
      (∀ i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap L ℂ) ⟶ vectorOpen A (models i j).Uₐ,
          v ≫ vectorOpenMap A (models i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (models i j) = (sF i j b).toMul) ∧
    let q := fun j : PairIndex I => φ (mark j.val.1 ⟨j.val.2,j.property⟩)
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm
    let exp := (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm.toAddMonoidHom.comp proj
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
    ∃ (hexp : Function.Surjective exp)
      (exactness : ∀ z, exp z = 0 ↔ ∃ k, data.Λ k = z),
    SigmaPeriods data.S data.Λ data.quasi ∧
    SlopeDisc data.S data.U₀ data.X data.Y data.ζ ⊤ ∧
    (∀ z, data.S z ≠ 0 → ∃ h, exp z = Point.some (data.X z) (data.Y z/2) h) ∧
    (∀ z, data.S z = 0 ↔ exp z = 0) ∧
    (∀ z : ℂ, ∃ a b : ℝ, z = a * data.Λ (1,0) + b * data.Λ (0,1)) ∧
    (∀ a, exp (logL a) = embL a) ∧
    (∀ a, logL (weierstrassBasePoint (markedShort g₂ g₃) K a) = log a) ∧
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
    let incl := fun j => (model j).inc
    ∀ (extend : ActionRankMilneExtension L) (descend : ActionRankLimit L) (multiply : ActionRankMilneMultiplication)

    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (classification :
      (∀ (d : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety),
        (∀ y, (d y).toMul = y.toMul ≫ u) → ∃ n : ℤ, ∀ y, d y = n • y) ∨
      ∃ (θ conjugation : Point ((markedShort g₂ g₃).baseChange K) →+ Point ((markedShort g₂ g₃).baseChange K)) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
        (∀ y, θ (θ y) = t • θ y - d • y) ∧
        (∀ i, conjugation (weierstrassBasePoint (markedShort g₂ g₃) K (points i)) = weierstrassBasePoint (markedShort g₂ g₃) K (points i)) ∧
        (∀ y, conjugation (θ y) = t • conjugation y - θ (conjugation y)) ∧
        ∀ (f : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety),
          (∀ y, (f y).toMul = y.toMul ≫ u) →
          ∃ a c : ℤ, ∀ y, identify (f y) = a • identify y + c • θ (identify y))
    (sub : ∀ B : AbelianVariety L, letI := ProductBase.baseTopology B K
      ∀ H : AddSubgroup (B.pointsOver K), IsClosed (H : Set (B.pointsOver K)) →
        IsConnected (H : Set (B.pointsOver K)) →
        (∀ σ : K ≃ₐ[L] K, ∀ y ∈ H, σ • y ∈ H) →
        ∃ (C : AbelianVariety L) (i : C.variety ⟶ B.variety) (_ : IsMonHom i),
          IsClosedImmersion i.left ∧ (mapFieldPoints (L:=K) i).range = H)
    (polar : ∀ (B C : AbelianVariety L) (i : C.variety ⟶ B.variety) [IsMonHom i],
        IsClosedImmersion i.left → ∃ (r : B.variety ⟶ C.variety) (_ : IsMonHom r) (n : ℕ),
          0 < n ∧ i ≫ r = C.multiplication (n:ℤ))
    (division : ∀ (B : AbelianVariety L) (R : B.points),
      DenseRange (fun n : ℤ => pointSupport B.variety (n • R).toMul) → CD17 B R K)
    (hdim : 0 < d)

    (targets : Set ImageTarget) (targetsData : ∀ target ∈ targets, ProbeTargetData target)
    (ext : ∀ target ∈ targets, target.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (roots : ∀ x : K, x ^ twistOrder prime = 1 → ∃ y : L, algebraMap L K y = x)
    (embK : K →+* Cp) (localMap : ℚ_[prime] →+* Cp)
    (S Δ : PairIndex I → ℚˣ) (Θ tq : PairIndex I → ℚ_[prime])
    (hΘ : ∀ j, Θ j ≠ 0)
    (small : ∀ j, ‖tq j‖ ≤ twistRadius prime)
    (normUnit : ∀ j, ‖((Δ j : ℚ) : ℚ_[prime]) / Θ j‖ = 1)
    (hv : markedPlace (embK.comp (algebraMap L K)) ≠ ⊥),
    ∃ (b : ℕ) (hb : 0 < b), b = 100*d^(2*order)*(2*order) ∧ ∃ coord : ∀ j, fieldRows (torus j) K → K,
      (∀ j (x : fieldRows (torus j) K) (t : Kˣ),
        coord j (x + Additive.ofMul (unitPoint L K Unit (fun _ => Additive.ofMul t) ≫ incl j)) =
          coord j x * (t : K)) ∧
      (∀ j (w : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ),
        w ≫ vectorOpenMap A (model j).Uₐ = fieldPointArrow L K ≫
          (Function.surjInv sur (points j.val.1)).toMul →
        coord j (Additive.ofMul (w ≫ actionMilneSection (model j))) =
          algebraMap L K (orbitUnitCast L (S j) : L)) ∧
    ∀ (mult : ℕ) (hm : 2 ≤ mult) (a : PairIndex I → ℤ)
      (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (choice : MarkIndex I (PairIndex I) → ℤ)
      (x : MarkParam I (PairIndex I) → ℚ_[prime]),
    rankStopSectionRoots (markedShort g₂ g₃) exp data.Λ hexp injΛ exactness G₀ A.variety
      torBase u₀ v₀ sq identify points incl data.quasi data.X data.Y data.ζ logL embed value order b D embK localMap
      (fun j => ((S j : ℚ) : ℚ_[prime])) (fun j => ((Δ j : ℚ) : ℚ_[prime])) Θ tq coord
      hb mult hm a poly choice x τK →
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let Ω := twistPeriods data.Λ data.quasi
      ∃ (ε : ℂ) (z t : I → ℂ) (gamma₀ : PairIndex I → ℂ),
      let liftCols := twistLiftColumns z t
      let d := Fintype.card (MarkWord I (PairIndex I) (2*order))
      let w := twistStoppedVector row col ε Ω liftCols gamma₀ 0
      ∃ b₀ : ℕ, 0 < b₀ ∧
        ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
        (∀ᶠ l in atTop, ∀ i < j l,
          cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
          stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
        (∀ᶠ t in atTop, markStopped order d w (cutoff b₀ t) (level b₀ d t) (j t)) ∧
        let forms := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*order)) (pureCoordinates (2*order) w)
          (cutoff b₀ t) (stageError d (level b₀ d t)) (j t)
        let pool := scaledPool b₀ j
        ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b₀ t (j t)) ∧
          (∀ t, NeZero (seq t ^ (2*order))) ∧ (∀ t, q t ∣ seq t ^ (2*order)) ∧
          (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*order)) ∧
          (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
            ConditionedAt (fun _ : Fin (2*order) => (Col.scalar : Col I (PairIndex I))) (pureCoordinates (2*order) w)
              (forms t) (pool t) prime (2*order) (stageSize d (level b₀ d t) (j t)) (q t)) ∧
          RankStopStable row col ε order w (cutoff b₀) j (level b₀ d) ∧
          ChosenOrbitSequenceAt row col order poly choice prime x seq := by
  intro data _ u rep period lat degE family proj hproj affine zeros lg law realize
    place _ _ d order hr₀ idx injΛ projV originPt horigin compat₀ _ torusLaw lines
    nx₀ ny₀ hζ hX horient dlmf compact hI K _ _ _ _ _ τK D _ image P
  have supply := actionPolarSupply (C:=A) e g₂ g₃ u rep lines
  have labels : ∀ i j, φ₀ (P i j) = points j.val := fun i j => Function.surjInv_eq sur _
  obtain ⟨torus,grp,comm,torBase,mon,⟨polarData⟩⟩ :=
    actionPolarLabelChoice (C:=A) e g₃ φ₀ points ind P labels supply
  obtain ⟨G₀,grp₀,comm₀,u₀,v₀,sq,hu,hv,G,groupG,commG,r₀,vE,joint,hr,he'⟩ :=
    rankStopActualPull E.projection torus torBase
  obtain ⟨base,_,baseProj⟩ := actionRankPiGroup I A.variety
  obtain ⟨models,_⟩ := actionPolarLabels (C:=A) P
    (fun i j => torus (labelPair i j)) (fun i j => torBase (labelPair i j)) e g₂ g₃ u rep φ₀ points ind labels polarData
  haveI fin : LocallyOfFiniteType G₀.hom := actionProduct_locallyOfFiniteType torBase u₀ v₀ sq
    (fun j => (actionRankSingleFinite (models j.val.1 ⟨j.val.2,j.property⟩)).2.2)
  refine ⟨torus,grp,comm,torBase,mon,polarData,G₀,grp₀,comm₀,u₀,v₀,sq,hu,hv,fin,?_⟩
  have complete := rankStopActualMilne E e he s hs k c hc A₀ hmodel g₂ g₃ prime Cp
    W M int₁ int₂ int₃ int₄ int₆ eq₂ eq₃ h hh heightNorm H parallelogram h₀ diff l ml extn φ₀ inj₀ sur points ind P labels
    G torus torBase G₀ u₀ v₀ sq r₀ vE joint data u rep period lat degE family proj hproj affine zeros lg law realize
    place d order hr₀ idx injΛ projV originPt horigin compat₀ torusLaw polarData
    nx₀ ny₀ hζ hX horient dlmf compact hI τK D image
  refine Exists.imp (fun models₀ pair => ?_) complete
  refine And.imp_right (fun start => ?_) pair
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  refine Exists.imp (fun witness1 h0 => ?_) start
  refine And.imp_right (fun h1 => ?_) h0
  refine Exists.imp (fun witness2 h2 => ?_) h1
  refine Exists.imp (fun witness3 h3 => ?_) h2
  refine And.imp_right (fun h4 => ?_) h3
  refine And.imp_right (fun h5 => ?_) h4
  refine And.imp_right (fun h6 => ?_) h5
  refine And.imp_right (fun h7 => ?_) h6
  refine Exists.imp (fun witness4 h8 => ?_) h7
  refine Exists.imp (fun witness5 h9 => ?_) h8
  refine Exists.imp (fun witness6 h10 => ?_) h9
  refine Exists.imp (fun witness7 h11 => ?_) h10
  refine Exists.imp (fun witness8 h12 => ?_) h11
  refine And.imp_right (fun h13 => ?_) h12
  refine Exists.imp (fun witness9 h14 => ?_) h13
  refine Exists.imp (fun witness10 h15 => ?_) h14
  refine And.imp_right (fun h16 => ?_) h15
  refine And.imp_right (fun h17 => ?_) h16
  refine And.imp_right (fun h18 => ?_) h17
  refine And.imp_right (fun h19 => ?_) h18
  refine And.imp_right (fun h20 => ?_) h19
  refine And.imp_right (fun h21 => ?_) h20
  refine And.imp_right (fun h22 => ?_) h21
  refine And.imp_right (fun h23 => ?_) h22
  refine And.imp_right (fun h24 => ?_) h23
  refine And.imp_right (fun h25 => ?_) h24
  refine And.imp_right (fun h26 => ?_) h25
  refine And.imp_right (fun h27 => ?_) h26
  refine And.imp_right (fun h28 => ?_) h27
  refine And.imp_right (fun h29 => ?_) h28
  refine And.imp_right (fun h30 => ?_) h29
  refine And.imp_right (fun h31 => ?_) h30
  refine And.imp_right (fun h32 => ?_) h31
  refine And.imp_right (fun h33 => ?_) h32
  intro extend descend multiply fw classification sub polar division hdim targets targetsData
    ext flux seed roots embK localMap S Δ Θ tq hΘ small normUnit hPlace
  have result := h33 extend descend multiply fw classification sub polar division hdim targets targetsData
    ext flux seed roots embK localMap S Δ Θ tq hΘ small normUnit hPlace
  refine Exists.imp (fun b h34 => ?_) result
  refine Exists.imp (fun hb h35 => ?_) h34
  refine And.imp_right (fun h36 => ?_) h35
  refine Exists.imp (fun coord h37 => ?_) h36
  refine And.imp_right (fun h38 => ?_) h37
  refine And.imp_right (fun h39 => ?_) h38
  intro mult hm a poly choice x run
  apply h39 mult hm a poly choice x
  exact rankStopSectionRootsActual (markedShort g₂ g₃) _ data.Λ witness9 injΛ witness10 G₀ A.variety
    torBase u₀ v₀ sq witness1 points (fun j => (models₀ j.val.1 ⟨j.val.2,j.property⟩).inc)
    data.quasi data.X data.Y data.ζ _ _ _ order b D embK localMap
    (fun j => ((S j : ℚ) : ℚ_[prime])) (fun j => ((Δ j : ℚ) : ℚ_[prime])) Θ tq coord
    hb mult hm a poly choice x τK h27.left run
#print axioms rankStopActualTori
end Q484.HeightFull
