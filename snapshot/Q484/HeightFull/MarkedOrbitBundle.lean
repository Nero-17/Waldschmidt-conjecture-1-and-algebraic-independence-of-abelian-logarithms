import Q484.HeightFull.MarkedOrbitRigid
import Q484.HeightFull.MarkedJointProjection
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
local instance orbitBundleLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
local instance orbitBundleProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
include he hs in
theorem markedOrbitBundle (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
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
      (rigid : ∀ i j, IntegralTorus.schemeTorus L Unit ≅ pullback (torBase (labelPair i j)) (1 : Over.mk (𝟙 _) ⟶ A.variety))
      [GrpObj (Q484.Mixed.schemeTorus L Unit)]
      [∀ i j, IsMonHom (show Q484.Mixed.schemeTorus L Unit ⟶ torus (labelPair i j) from actionKernelIncl (torBase (labelPair i j)) (rigid i j))]
      (comult : actionKernelComult L)
      (models : ∀ (i : I) (j : Ku i), ActionMilneModel (torBase (labelPair i j)) e (restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)))
      (heq : ∀ i j, actionKernelIncl (torBase (labelPair i j)) (rigid i j) = (models i j).inc)
      (basePt : ∀ i, φ₀ (markedGroundMap ((vE ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection) Rstar) = points i)
      (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
      (nx₀ : ∀ i, markedX (points i) ≠ 0) (ny₀ : ∀ i, markedY (points i) ≠ 0)
      (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
      (hX : data.X = FW.wp data.periods) (horient : 0 < (data.periods.a / data.periods.b).im)
      (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime)
      (compact : FW.RainerCompact data.periods) (imag : L),
    let source := n₀ • Rstar
    let label := fun (i : I) (j : Ku i) => points j.val
    let nx := fun (i : I) (j : Ku i) => nx₀ j.val
    let ny := fun (i : I) (j : Ku i) => ny₀ j.val
    let E₀ := data.markedLogChart hζ proj log law label affine zeros nx ny
    ∀ (z t : I → ℂ) (ht : ∀ i, restrictPoints E.total (fieldPointArrow L ℂ) (R i) = data.expV (z i,t i)),
    let logZ := fun i => n₀ • z i
    let logT := fun i => n₀ • t i
    ∃ (Uₐ : ∀ i, Ku i → A.variety.left.Opens) (secT : ∀ i j, vectorOpen A (Uₐ i j) ⟶ torus (labelPair i j))
      (units : ∀ i, Ku i → Lˣ),
    (∀ i j, secT i j ≫ torBase (labelPair i j) = vectorOpenMap A (Uₐ i j)) ∧
    (∀ i j, Uₐ i j = (models i j).Uₐ ∧ HEq (secT i j) (actionMilneSection (models i j))) ∧
    (∀ i j, ∃ v : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ vectorOpen A (Uₐ i j),
      v ≫ vectorOpenMap A (Uₐ i j) = (n₀ • Rstar).toMul ≫ ((vE ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection) ∧
      ((Additive.ofMul ((n₀ • Rstar).toMul ≫ (r₀ ≫ v₀ ≫ Pi.π torus (labelPair i j))) : schemePoints (torus (labelPair i j)) (Over.mk (𝟙 (Spec (CommRingCat.of L))))) -
        Additive.ofMul (v ≫ secT i j)).toMul =
        IntegralTorus.unitSections L Unit (fun _ => Additive.ofMul (units i j)) ≫ actionKernelIncl (torBase (labelPair i j)) (rigid i j)) ∧
    ∀ (central : PairIndex I → ℂ) (hcentral : ∀ i : I, ∀ j : Ku i,
        algebraMap L ℂ (units i j : L) * sigmaInverse E₀.S (logZ i) (E₀.q (.inl i) j) =
        Complex.exp (centerExtend central (.inl i) j - logT i * E₀.q (.inl i) j)),
    let e₀ := (modeColumns I).trans idx.symm
    let flip := columnFlip ∘ idx
    let w := max 157 (⌈timeA⌉₊+1) + 7
    let matrix := fullPeriods idx.symm (twistPeriods data.Λ data.quasi) (twistLiftColumns logZ logT) central
    let mats : Fin a → Matrix (Fin d) (Fin d) ℂ := fun _ => jetSymbol
      (algebraicMatrix e₀ (fun i j => E₀.ζ (E₀.q i j)) E₀.q matrix flip)
    ∃ limit : ℕ, Fintype.card Idx + 15 * ∑ i, Fintype.card (Ku i) ≤ limit ∧
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ {θ : ℝ}, 0 ≤ θ → ∀ᶠ n in atTop,
    let N := m n ^ a
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F] (σF : F →ₐ[ℚ] ℂ),
    letI : Algebra F ℂ := σF.toRingHom.toAlgebra
    ∀ [IsScalarTower L F ℂ],
    let σ := algebraMap L F
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) ((vE ≫ Pi.π (fun _ : I => E.total) i)))
    let pr := fun i j => mapFieldPoints (L:=F) (torBase (labelPair i j))
    let lift := fun i j => mapFieldPoints (L:=F) ((r₀ ≫ v₀ ≫ Pi.π torus (labelPair i j)))
    ∀ [NeZero N] [Nonempty (Fin ⌈(X (m n))^3⌉₊)]
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F),
    let incl := restrictPoints A.variety (fieldPointArrow L F)
    let mark := fun i j => incl (P i j)
    ∀ (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hvec : ∀ r z Y, Good (fun i => E.project _ (p z i)) mark → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E (fun i => vE ≫ Pi.π (fun _ : I => E.total) i) (𝟙 A.variety) e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        vec r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap L F c),
    ∀ (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (cop : ¬ prime ∣ N),
    let inc := fun i j => actionKernelIncl (torBase (labelPair i j)) (rigid i j)
    ∃ (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ),
      (∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L F Unit (fun _ => a) ≫ inc i j) ∧
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    ∀ (power c₀ : ℕ) (heightE C₀ uCost boundA C : ℝ) (w₀ : Col I (PairIndex I) → ℂ)
    (fw : complexBallApproximation F)
    (hu : ((w+w+50+130:ℕ):ℝ) ≤ uCost)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m n:ℝ)^(a * (labelExponent I + 2) + 1))
    (hC₀ : ((w+154+50:ℕ):ℝ) ≤ C₀) (hC : 1 ≤ C)

    (Q : Z) (hQ : N • Q = restrictPoints G (fieldPointArrow L F) Rstar)
    (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (hiσ : σF (algebraMap L F imag) = Complex.I)
    (grididx : Fin (a*(⌈X (m n)^3⌉₊*d)) ≃ Fin a × (Fin ⌈(X (m n))^3⌉₊) × Fin d)
    (V : Fin a → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * mats t = 1)
    (hbase : (Fin a → Fin d) → L)
    (vals : (Fin a → Fin d) → F) (hbase₀ : ∀ i, vals i = algebraMap L F (hbase i))
    (hdir : globalFullTransform mats (fun i => σF (vals i)) = fun x => ∏ t, (w₀ ∘ idx) (x t))
    (ζ : F) (hrootval : σF ζ = ZMod.stdAddChar (1 : ZMod (N))) (hroot : ζ ^ (N) = 1)
    (big small : ℝ) (hB : 1 ≤ big) (hB' : big ≤ ((m n):ℝ)^boundA) (hb : 1 ≤ small) (hb' : small ≤ ((m n):ℝ)^boundA)
    (hM : ∀ t i j, ‖mats t i j‖ ≤ big) (hV : ∀ t i j, ‖V t i j‖ ≤ big)
    (hdv : ∀ i, (c₀:F)*vals i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (vals i)‖ ≤ small) (hb₁ : small ≤ ((m n):ℝ)^power) (hB₁ : big ≤ ((m n):ℝ)^power),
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
    ModelAt L F a d (m n) ((deg n:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) power c₀ heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ uCost timeA boundA C ⊥ (fun g₁ => orbitGridUnit (N := N) idx (act g₁)) (w₀ ∘ idx) := by
  let T := fun i j => torus (labelPair i j)
  let toBase := fun i j => torBase (labelPair i j)
  let liftT := fun i j => r₀ ≫ v₀ ≫ Pi.π torus (labelPair i j)
  let liftV := fun i => vE ≫ Pi.π (fun _ : I => E.total) i
  intro Rstar hR data _ u rep period lat degE family proj hproj affine zeros lg law realize
    place _ _ d a ha δ hδ hle timeA idx injΛ projV originPt horigin compat₀ rigid _ _ comult models heq basePt
    n₀ hn₀ nx₀ ny₀ hζ hX horient legendre dlmf compact imag
  intro source label nx ny E₀ z t ht
  have projT := markedJointProjection torBase u₀ v₀ sq E r₀ vE joint
  obtain ⟨Uₐ,secT,units,hπ,provenance,hunit,branch⟩ :=
    markedOrbitRigid E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp
      W M int₁ int₂ int₃ int₄ int₆ eq₂ eq₃ h hh heightNorm H parallelogram h₀ diff l ml extn φ₀ inj₀ sur points ind P labels
      G T toBase liftT liftV Rstar hR data u rep period lat degE family proj hproj affine zeros lg law realize
      place d a ha δ hδ hle timeA idx injΛ projV originPt horigin compat₀ rigid comult models heq basePt projT n₀ hn₀
      nx₀ ny₀ hζ hX horient legendre dlmf compact imag z t ht
  refine ⟨Uₐ,secT,units,hπ,provenance,hunit,?_⟩
  intro central hcentral
  obtain ⟨limit,hlimit,maker⟩ := branch central hcentral
  refine ⟨limit,hlimit,?_⟩
  intro m deg scale θ hθ
  filter_upwards [maker scale hθ] with n rate
  intro N F _ _ _ _ σF
  letI : Algebra F ℂ := σF.toRingHom.toAlgebra
  intro _ σ move uni
  obtain ⟨lgF,D,lawF,realizeF,row⟩ := rate F σF
  intro Z p pr lift _ _ aff inj hx hy vec incl mark compat hvec embedP norm cop incF
  obtain ⟨κ,hi,hz,mem,hcoords,haff,hzero,hcompat,finish⟩ :=
    row aff inj hx hy vec compat hvec embedP norm cop
  refine ⟨κ,hi,?_⟩
  intro base power c₀ heightE C₀ uCost boundA C w₀ fw hu hfield hC₀ hC Q hQ β₀ hiσ grididx V
    hVM hbase vals hbase₀ hdir ζ hrootval hroot big small hB hB' hb hb' hM hV hdv hall hb₁ hB₁
  let datum := schemeAffineDatum e (markedShort g₂ g₃) aff period data.projC data.onto hz mem data.X data.Y hcoords uni haff hzero hcompat inj
      (fun i => liftV i ≫ E.projection) (fun _ => inferInstance) P
  have hbase' := (schemeAffineProjection e (markedShort g₂ g₃) aff period data.projC data.onto hz mem data.X data.Y hcoords uni haff hzero hcompat inj E liftV P).1
  obtain ⟨⟨vker⟩,vsur⟩ := markedJointOrbitData torBase u₀ v₀ sq E degE r₀ vE joint datum hbase'
  exact finish power c₀ heightE C₀ uCost boundA C w₀ fw hu hfield hC₀ hC Q hQ β₀ hiσ grididx V
    hVM hbase vals hbase₀ hdir ζ hrootval hroot big small hB hB' hb hb' hM hV hdv hall hb₁ hB₁ vker vsur

#print axioms markedOrbitBundle
end Q484.HeightFull
