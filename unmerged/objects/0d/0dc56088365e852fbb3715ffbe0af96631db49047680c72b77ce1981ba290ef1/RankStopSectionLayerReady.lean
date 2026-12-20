import Q484.HeightFull.RankStopSectionLayerSite
import Q484.HeightFull.RankStopSectionRowStage
import Q484.HeightFull.RankStopSectionLayerPrime
import Q484.HeightFull.RankStopSectionLayerCoords
open Q484.JointCrystal
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

open Q484.CompareFull Q484.TraceComplex Q484.OnePlaceFull Q484.QuantTheta Q484.MovingCompare Q484.General Q484.Perimeter Q484.TraceNext Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.Tensor Q484.Spectral Q484.Smooth Q484.Corners Q484.Compression
attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact

open Q484.CompareFull.Split Q484.HeightFull Q484.AddChange Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open Q484.HeightDisk Q484.Arch Q484.ReceivingFull Q484.PositiveSection Q484.ChartPhysical Q484.FourierCut Q484.Local Q484.NodeVary Q484.QuantTheta Q484.Signed.Direct Q484.HeightGrid.Direct
attribute [local instance] sectionAlgebra
set_option maxRecDepth 16384
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 8192
variable {I : Type} [LinearOrder I] [Fintype I]
local instance sectionLayerReadyFin : ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
def rankStopSectionLayerReady  {K L : Type}
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [Algebra K ℂ] {Ab : AbelianVariety K} {Ext : VectorExtension Ab}
  {emb : Ab.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion emb]
  {sec : ∀ i, standardObject Ab emb i ⟶ Ext.total} {coef : K}
  (D : WeierstrassCurve.Affine ℤ)
  (data : MarkedArchClassical Ext emb sec coef (algebraMap ℚ K ((D.c₄ : ℚ)/12)))
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
  (hexp : Function.Surjective exp) (hinj : Function.Injective data.Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, data.Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]

 {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ Ab.variety)
    (arrow : G ⟶ (∏ᶜ fun _ : I => Ab.variety)) (v : G ⟶ (∏ᶜ S))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints Ab.variety (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    
    (log : Point (W.baseChange L) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (r₀ : ℕ)
    (embL : L →+* Cp) (localMap : ℚ_[p] →+* Cp)
    (smallS dRatio Θ tq : PairIndex I → ℚ_[p])
    (coord : ∀ j, fieldRows (S j) L → L)
    (mult : ℕ) (a : PairIndex I → ℤ)
    (x : MarkParam I (PairIndex I) → ℚ_[p])

    [Nonempty I] (τ : L →ₐ[K] ℂ)
    (axisId : Fin Ext.degree) (hc : coef ≠ 0)
    (hs : ∀ i, sec i ≫ Ext.projection = standardMap Ab emb i)
    (chart : EllipticChart (Labels (upperMarks (I:=I))))
    [NormedAlgebra ℚ_[p] Cp]
    (z₀ : I → ℚ)
    (heEmb : emb ≫ projection (Fin 3) K = Ab.variety.hom) (A₀' : Fin 5 → K)
    (model : VectorAffineModel emb A₀') (t : I → K) (imag : K) (extra : ℕ)
    : Prop :=
    ∀ logp : ℚ_[p] → ℚ_[p], logp p = 0 →
      (∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y) →
      (∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → logp (NormedSpace.exp y) = y) →
    ∀ rad : ℝ, (∀ j, ‖logp (dRatio j / Θ j) + tq j‖ < rad) →
      rad < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) →
    ∀ Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
    ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j)) →
    (∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [FiniteDimensional K M]
        [Algebra M L] [IsScalarTower K M L],
      ∃ σ : ↥(primesOverFinset (markedPlace (embL.comp (algebraMap K L))) (𝓞 M)) → L →+* Cp,
      (∀ place (a : K), σ place (algebraMap K L a) = embL (algebraMap K L a)) ∧
      (∀ place, markedPlace ((σ place).comp (algebraMap M L)) = place.val) ∧
      ∀ place j, σ place (coord j (mapFieldPoints (v ≫ Pi.π S j) (restrictPoints G (fieldPointArrow K L) Rstar))) /
          localMap (smallS j * Θ j * NormedSpace.exp (-tq j)) =
          localMap (NormedSpace.exp (logp (dRatio j / Θ j) + tq j))) →
    let zC := fun i => log (weierstrassBasePoint W L (P i))
    let sC := fun i => -2 * data.X (zC i) / data.Y (zC i)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let V := fun j : PairIndex I => value j (embed j (mapFieldPoints (v ≫ Pi.π S j)
      (restrictPoints G (fieldPointArrow K L) Rstar))) (zC (row j))
    let tC := fun i => data.ζ (zC i) - 1 / sC i
    let gamma := fun j => twistLiftGamma row tC (zC ∘ col) V j + a j * twistTau
    (∀ i, tC i - data.ζ (zC i) = -(1 / sC i)) →
    (∀ j, Complex.exp (gamma j - tC (row j) * zC (col j)) = V j) →
    let place := markedPlace (embL.comp (algebraMap K L))
    letI : place.IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).1
    letI : place.LiesOver (Ideal.span {(p : ℤ)}) := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.1
    letI := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.2
    let ix := (Fintype.equivFin (Col I (PairIndex I))).symm
    let Wbase : WeierstrassCurve ℚ := D.map (Int.castRingHom ℚ)
    let betti : CurveBetti W L := ⟨exp,data.Λ,hexp,hinj,exactness,torsionCountOfPeriods W exp data.Λ hexp hinj exactness⟩
    ∀ {seq Δ : ℕ → ℕ}, PaperScale seq Δ →
    ∀ (W₁ T₁ : PowerSeries ℚ), Q484.HeightDisk.LongWEquation Wbase W₁ →
      PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W₁) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
    let N := seq i ^ (2*r₀)
    ∀ [NeZero N], ¬ p ∣ N → mult.Coprime N →
    ∀ (F : IntermediateField K L) [FiniteDimensional K F] [Normal K F],
    letI : NumberField F := towerNumberField K F
    letI : Algebra F ℂ := (τ.comp F.val).toRingHom.toAlgebra
    let base := fun i => mapFieldPoints (L:=F) (arrow ≫ Pi.π (fun _ : I => Ab.variety) i)
    let lift := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (v ≫ Pi.π S ⟨(i,j.val),j.property⟩)
    ∀ (Q : schemePoints G (Over.mk (fieldSpecMap K F))) (_ : N • Q = restrictPoints G (fieldPointArrow K F) Rstar)
      (β : killedBy N (Ab.pointsOver F) ≃+ ZMod N × ZMod N)
      (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K F))) ≃+ TorsionCoords I N)
      (root : ZMod N ≃+ killedBy N (Additive Fˣ)),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) →
      (∀ y, β y = betti.basis N (NeZero.ne _) (torsionProjection N
        (identify.toAddMonoidHom.comp (towerPoints K F L Ab.variety)) y)) →
      (∀ (κ : ∀ (i : I) (j : upperMarks i), (mapFieldPoints (L:=F) (f ⟨(i,j.val),j.property⟩)).ker ≃+ Additive Fˣ),
        (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ incl ⟨(i,j.val),j.property⟩) →
        (∀ (i : I) (j : upperMarks i) x, mapFieldPoints (L:=F) (f ⟨(i,j.val),j.property⟩) (lift i j x) = base i x) ∧
        (∀ x i, base i (basis.symm x).val = (β.symm (x.1 i)).val) ∧
        (∀ x, (basis x).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j x.val =
          ((κ i j).symm (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val).val)) →
      rankStopSectionRowStage p place
        ⟨Ab,Ext,emb,inferInstance,heEmb,sec,hs,axisId,coef,hc,A₀',model⟩
        data mult ix chart exp t imag r₀ extra (fun i => mult • zC i) (fun i => mult • tC i) (mult • gamma)
        (seq i) C β root Wbase W₁ T₁ Cp x z₀

theorem rankStopSectionLayerReadyActual  {K L : Type}
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [Algebra K ℂ] {Ab : AbelianVariety K} {Ext : VectorExtension Ab}
  {emb : Ab.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion emb]
  {sec : ∀ i, standardObject Ab emb i ⟶ Ext.total} {coef : K}
  (D : WeierstrassCurve.Affine ℤ)
  (data : MarkedArchClassical Ext emb sec coef (algebraMap ℚ K ((D.c₄ : ℚ)/12)))
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
  (hexp : Function.Surjective exp) (hinj : Function.Injective data.Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, data.Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]

 {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ Ab.variety)
    (arrow : G ⟶ (∏ᶜ fun _ : I => Ab.variety)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I Ab.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints Ab.variety (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    
    (log : Point (W.baseChange L) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (r₀ b : ℕ)
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType Ab.variety.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (embL : L →+* Cp) (localMap : ℚ_[p] →+* Cp)
    (smallS dRatio Θ tq : PairIndex I → ℚ_[p])
    (coord : ∀ j, fieldRows (S j) L → L)
    (hb : 0 < b) (mult : ℕ) (hm : 2 ≤ mult) (a : PairIndex I → ℤ)
    (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (choice : MarkIndex I (PairIndex I) → ℤ)
    (x : MarkParam I (PairIndex I) → ℚ_[p])

    [Nonempty I] (τ : L →ₐ[K] ℂ)
    (axisId : Fin Ext.degree) (degE : Ext.degree = 1) (hc : coef ≠ 0)
    (hs : ∀ i, sec i ≫ Ext.projection = standardMap Ab emb i)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hΩmat : (twistPeriods data.Λ data.quasi).det = twistTau)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (hI : ∃ y : K, y^2 = -1)
    (hr : 0 < r₀) (c b₀ : ℕ) (A₀ α₁ : ℝ) (ha₁' : 0 < α₁) (hA : 0 ≤ A₀)
    (p₁ u₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (hp : 1 ≤ p₁) 
    (chart : EllipticChart (Labels (upperMarks (I:=I))))
    (coeff : (Fin (2*r₀) → Col I (PairIndex I)) → ℚ) (hne : MvPolynomial.aeval (fun j => (choice j : ℂ)) poly ≠ 0)
    (read : ∀ y, continuousRationalFunctional ℂ coeff (markedSample r₀ (twistPeriods data.Λ data.quasi).adjugate y) =
      (twistPeriods data.Λ data.quasi).adjugate.det ^ r₀ * MvPolynomial.aeval y poly)
    [NormedAlgebra ℚ_[p] Cp]

    (hb₀' : 2*r₀+59 ≤ b₀) (ha₀' : b₀+8 ≤ a₀)
    (hα : α₁ ≤ exponent (Fintype.card (Col I (PairIndex I))) (2*r₀))
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ PairIndex I) (z₀ : I → ℚ)
    (heEmb : emb ≫ projection (Fin 3) K = Ab.variety.hom) (A₀' : Fin 5 → K)
    (model : VectorAffineModel emb A₀') (t : I → K) (imag : K) (extra : ℕ)
    [IsScalarTower K L ℂ] (hτ : τ = IsScalarTower.toAlgHom K L ℂ)
    (ax : ∀ j (a : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit
      (fun _ => a) ≫ incl j))) 0 = algebraMap L ℂ (a.toMul : L))
    (run : rankStopSectionLayerReady D data W exp hexp hinj exactness G f arrow v identify P incl log embed value r₀
      embL localMap smallS dRatio Θ tq coord mult a x τ axisId hc hs chart z₀ heEmb A₀' model t imag extra) :
    rankStopSectionLayerSite D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ axis z₀ heEmb A₀' model t imag 1 extra := by
  subst τ
  unfold rankStopSectionLayerSite
  intro logp hlog hmul he rad hrad hu Rstar proj ext zC sC row col V tC gamma Ω bC w
    ht hg hcomp hsc hcent dcol j growth stop prev k₁ incMap hex hinc ha d H levels base pool deg forms
    seq q scale nz hq hdpool sample fields fin normal composite M size surG surB
    π φ i projected Q hQ β basis hβ hproj htor stable root hroot cop
  intro place Ωmat hΩ Ω₀ bb centralGamma ε₀ eF Wbase periods curve hpos hU hdet ha₀ hb₀ simple zeros C
    cA hca d₀ ix hd hex₀ hc₀ ha' hA' budget Emin equivMode P₀ flipC
    W₁ T₁ hw₀ hflow power M₀ sub V₀ hv₀ eqM good
  letI : place.IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).1
  letI : place.LiesOver (Ideal.span {(p : ℤ)}) := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.1
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.2
  letI := fin
  letI := normal
  letI := nz
  have prime := rankStopSectionLayerPrime hb growth sample
  obtain ⟨C',hc',stage⟩ := run logp hlog hmul he rad hrad hu Rstar proj ext ht hg scale W₁ T₁ hw₀ hflow
  refine rankStopSectionRowStageActual p place
    ⟨Ab,Ext,emb,inferInstance,heEmb,sec,hs,axisId,coef,hc,A₀',model⟩ data mult ix chart exp t imag r₀ extra
    (fun i => mult • zC i) (fun i => mult • tC i) centralGamma seq (IsScalarTower.toAlgHom K L ℂ)
    fields β root Wbase W₁ T₁ Cp x z₀ ⟨C',hc',?_⟩
  filter_upwards [stage,prime,cop] with l use hp' hcop
  intro F nz'
  refine @use (nz l) hp' hcop (fields l) (fin l) (normal l) (Q l) (hQ l) (β l) (basis l) (root l)
    (hroot l) (hβ l) ?_
  intro κ hi
  exact rankStopSectionLayerCoords f arrow v sq identify incl incMap hex hinc embed value ax
    (fields l) (seq l ^ k₁) (algebraicBettiBasis W L exp data.Λ hexp hinj exactness _ (NeZero.ne _) (ha _ (NeZero.ne _)))
    (β l) (basis l) (root l) (hroot l) κ hi (hβ l) (hproj l) (htor l)
#print axioms rankStopSectionLayerReadyActual
end Q484.Height
