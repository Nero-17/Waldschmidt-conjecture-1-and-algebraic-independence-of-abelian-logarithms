import Q484.JointCrystal.Entry75SigmaGround
import Q484.SingleCrystal.ChainRootIndependentLift
open Q484.Division Q484.AddGraph Q484.AddSection Q484.HeightGrid Finset
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option synthInstance.maxSize 8192
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

open NumberField IsDedekindDomain Q484.Height.MarkedUnit Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
open scoped NumberField
set_option quotPrecheck false
variable {I K : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Field K] [NumberField K] [Algebra K ℂ] 
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Blk" => CurveBoxBlock I
local notation "WindowLabels" => (upperMarks (I:=I))
variable {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z] [LocallyOfFiniteType Z.hom]
local instance (priority := 2000) Entry75SigmaLiftDecidable {D : Type} [Field D] [Algebra K D] (T : IntermediateField K D) :
    DecidableEq (↥T) := Classical.typeDecidableEq _

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc
theorem entry75SigmaLift
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216)
    (M₀ M₁ : ManyNodeVectorModel K)
    (m : ℤ) (hm : m ≠ 0)
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ M₁.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => M₁.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I M₁.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => M₁.A.variety) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (emb : M₁.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = M₁.A.variety.hom)
    (poles : PairIndex I → schemePoints M₁.A.variety (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (poles j))
    (ind : LinearIndependent ℤ (fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P))
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [IsAlgClosed D] [CharZero D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (d₁ : CurveBetti (markedShort (g₂ true) (g₃ true)) D)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (family₀ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (g₂ true))
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (g₂ true) (g₃ true)).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (g₂ true) (g₃ true)) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    (d₀ : CurveBetti (markedShort (g₂ false) (g₃ false)) D)
    (b₀ : M₀.A.pointsOver D ≃+ Point (((markedShort (g₂ false) (g₃ false))).baseChange D))
    (hb₀ : letI := weierstrassAction (markedShort (g₂ false) (g₃ false)) D
           ∀ (g : D ≃ₐ[K] D) y, b₀ (g • y) = g • b₀ y)
    (c₀ : M₀.A.pointsOver ℂ ≃+ (((markedShort (g₂ false) (g₃ false)).baseChange D).baseChange ℂ).Point)
    (c₁ : M₁.A.pointsOver ℂ ≃+ (((markedShort (g₂ true) (g₃ true)).baseChange D).baseChange ℂ).Point)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    {Gπ : Type*} [AddCommGroup Gπ] (chart : WindowTowerChart Gπ I)
    (imag : K) (g : Idx → K) (ys : ∀ i, Lab i → K)
    (pole : ℕ) (hpole : 1 ≤ pole) (hcard : ∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) :
    let mul := curve_torus_multiplication K (WindowTorus.waveComult K)
    let inc := fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ H j from (model j).inc)
    let charts := chart.chart
    let periods := chart.periods
    let lam := chart.Λ
    let eta := chart.η
    ∀
    (data : ∀ i, WindowChart (charts i) (periods i) (lam i) (eta i) i (doubleGridCurve (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) i) D)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (ys i j) = (charts i).Y ((charts i).q i j))
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = d₀.exp x)
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = d₁.exp x)
    (um : ∀ i x, (data (.inl i)).u x = d₁.exp x)
    (per₀ : ∀ j, lam (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, lam (.inr (true,j)) = d₁.Λ)
    (perm : ∀ i, lam (.inl i) = d₁.Λ)
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c (g₂ false))

    (compat₀ : ∀ z x y h, b₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])



    (compat₁ : ∀ z x y h, b₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])


    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, eta (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, eta (.inr (true,j)) = D₁.quasi)
    (hz₀ : ∀ j, (charts (.inr (false,j))).ζ = D₀.ζ)
    (hz₁ : ∀ j, (charts (.inr (true,j))).ζ = D₁.ζ)
    (hzm : ∀ i, (charts (.inl i)).ζ = D₁.ζ)
    (ss : ∀ i : I, (charts (.inl i)).S = D₁.S)
    (s₀' : (charts (.inr (false,0))).S = D₀.S)
    (s₁' : (charts (.inr (true,0))).S = D₁.S)
    (x₀' : (charts (.inr (false,0))).X = D₀.X)
    (x₁' : (charts (.inr (true,0))).X = D₁.X)
    (y₀' : (charts (.inr (false,0))).Y = D₀.Y)
    (y₁' : (charts (.inr (true,0))).Y = D₁.Y)
    (qs : ∀ i : I, eta (.inl i) = D₁.quasi)
    (k : ∀ j, (mapFieldPoints (L:=D) (f j)).ker ≃+ Additive Dˣ)
    (hl : ∀ j a, ((k j).symm a).val = curveTorusInjection D mul (inc j) a)
    (sec : ∀ j, fieldRows M₁.A.variety D → fieldRows (H j) D)
    (right : ∀ j a, mapFieldPoints (f j) (sec j a) = a),
    let marks := fun i => m • markedGroundMap (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P
    let poleD := fun j : PairIndex I => restrictPoints M₁.A.variety (fieldPointArrow K D) (marks j.val.2)
    ∀ (ordinary : ∀ j (g : D ≃ₐ[K] D) a, a ≠ 0 → a ≠ poleD j → a ≠ -poleD j → g • sec j a = sec j (g • a))
    (exceptional : ∀ j a, a = 0 ∨ a = poleD j ∨ a = -poleD j →
      ∃ x, sec j a = restrictPoints (H j) (fieldPointArrow K D) x),
    let Log := fun a => Function.invFun d₁.exp (complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b₁ a))
    (∀ j a c, algebraMap D ℂ ((k j ⟨sec j a + sec j c - sec j (a+c), by
      change mapFieldPoints (L:=D) (f j) _ = 0
      rw [map_sub,map_add,right,right,right,sub_self]⟩).toMul : D) =
      sigmaMultiply D₁.S (Log a) (Log c) (Log (poleD j))) →
    (∀ i (j : upperMarks i), complexPointEmbedding (markedShort (g₂ true) (g₃ true)) D (b₁ (poleD ⟨(i,j.val),j.property⟩)) =
      d₁.exp ((charts (.inl i)).q (.inl i) j)) →
    ∃ z t : I → ℂ,
    ∃ (γ₀ : PairIndex I → ℂ) (Csample : ℝ), 0 ≤ Csample ∧
      entry75GroundData (markedShort (g₂ true) (g₃ true)) (markedShort (g₂ false) (g₃ false))
        ⟨M₀.A,b₀,c₀,d₀.exp,d₀.Λ,d₀.hexp,d₀.hinj,d₀.exactness⟩
        ⟨M₁.A,b₁,c₁,d₁.exp,d₁.Λ,d₁.hexp,d₁.hinj,d₁.exactness⟩
        Z P f r v sq emb hemb poles model place chart (twistLiftColumns z t) γ₀ g ys imag p Csample pole
        (1+15*(∑ i, Fintype.card (WindowLabels i))+15*(∑ i, Fintype.card (WindowLabels i)))
        (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) := by
  intro mul inc charts periods lam eta data hi hg hY u₀ u₁ um per₀ per₁ perm D₀ compat₀ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss
  intro s₀' s₁' x₀' x₁' y₀' y₁' qs k hl sec right marks poleD ordinary exceptional Log realize hp
  obtain ⟨Rvec,z,t,indR,ord,ground,initial⟩ := M₁.chainRootIndependentLift D₁ _ ind
  have aff : ∀ z, D₁.S z ≠ 0 → ∃ he, d₁.exp z = Point.some (D₁.X z) (D₁.Y z/2) he := by
    rw [← s₁',← x₁',← y₁']
    intro w hw
    obtain ⟨he,hw'⟩ := (data (.inr (true,0))).aff w hw
    exact ⟨he,(u₁ 0 w).symm.trans hw'⟩
  have exactness (w : ℂ) : d₁.exp w = 0 ↔ ∃ a, D₁.Λ a = w := by
    rw [← hΛ₁]
    exact d₁.exactness w
  have zeros (w : ℂ) : D₁.S w = 0 ↔ d₁.exp w = 0 :=
    (D₁.hz w).trans ((D₁.exactness w).trans (exactness w).symm)
  refine ⟨z,t,?_⟩
  have eqMarks : marks = fun i => m • M₁.E.project _ (Rvec i) := by
    funext i
    exact congrArg (m • ·) (ground i)
  have eqPole : poleD = fun j : PairIndex I => restrictPoints M₁.A.variety (fieldPointArrow K D)
      (m • M₁.E.project _ (Rvec j.val.2)) := by unfold poleD; rw [eqMarks]
  rw [eqPole] at ordinary exceptional realize hp
  exact entry75SigmaGround L M integral g₂ g₃ eq₂ eq₃ M₀ M₁ Rvec m hm indR P f r v sq
    emb hemb poles model ord ground D₁ D₁.disc d₁ aff D₁.h exactness zeros D₁.ode
    p hpn family₀ family₁ b₁ hb₁ hΛ₁.symm d₀ b₀ hb₀ c₀ c₁ place heq chart imag g ys pole hpole hcard
    data hi hg hY u₀ u₁ um per₀ per₁ perm D₀ compat₀ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss
    s₀' s₁' x₀' x₁' y₀' y₁' qs k hl sec right ordinary exceptional realize hp z t initial
#print axioms entry75SigmaLift
end
end Q484.JointCrystal

