import Q484.SingleCrystal.ChainRootActualVector
import Q484.SingleCrystal.ChainRootGroundVector
import Q484.SingleCrystal.ChainRootActualMarksOrder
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
variable {I F K : Type} [LinearOrder I] [Fintype I]
    [Field K] [Field F] [Algebra K F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₀ M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₀.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable {Z : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z]

variable
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    (Q : (schemePoints Z (Over.mk (fieldSpecMap K F))))
    (basis : killedBy N (schemePoints Z (Over.mk (fieldSpecMap K F))) ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "P₀" => (restrictPoints Z (fieldPointArrow K F) P)
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
open Q484.Height.MarkedUnit
open Q484.Local AlgebraicGeometry Q484.AddChange Q484.Projection.ProjectiveChart
variable (g₂₀ g₃₀ g₂₁ g₃₁ : K)
local notation "W₀" => (markedShort g₂₀ g₃₀)
local notation "W₁" => (markedShort g₂₁ g₃₁)
theorem chainRootActualMarkedVector
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ M₁.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => M₁.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I M₁.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => M₁.A.variety) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    [Normal K F] [IsGalois F L] [Normal K L]
    (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W₁ L)
    (b₀ : M₀.A.pointsOver L ≃+ Point ((W₀).baseChange L))
    (b₁ : M₁.A.pointsOver L ≃+ Point ((W₁).baseChange L))
    (φ₀ : A₀ →+ Point ((W₀).baseChange F)) (φ₁ : A₁ →+ Point ((W₁).baseChange F))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve W₀ W₁ i) F)
    (imag : K) (g₂ : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g₂ i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = (charts i).Y ((charts i).q i j))
    (u₀ : ∀ j x, (data (.inr (false,j))).u x = bettiPointCast (bettiComplexEq W₀ F L) (d₀.exp x))
    (u₁ : ∀ j x, (data (.inr (true,j))).u x = bettiPointCast (bettiComplexEq W₁ F L) (d₁.exp x))
    (um : ∀ i x, (data (.inl i)).u x = bettiPointCast (bettiComplexEq W₁ F L) (d₁.exp x))
    (per₀ : ∀ j, Λ (.inr (false,j)) = d₀.Λ)
    (per₁ : ∀ j, Λ (.inr (true,j)) = d₁.Λ)
    (perm : ∀ i, Λ (.inl i) = d₁.Λ)
    (marks : I → schemePoints M₁.A.variety (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (.of K)))))
    (mark : ∀ i : I, upperMarks i → A₁)
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val))
    :
    let π := fun (i : I) => mapFieldPoints (L:=F) (r ≫ Pi.π (fun _ : I => M₁.A.variety) i)
    
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (f ⟨(i,j.val),j.property⟩)
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (v ≫ Pi.π H ⟨(i,j.val),j.property⟩)
    ∀
    (κF : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ)
    (hk : ∀ j a, ((κF j).symm a).val = curveTorusInjection F mul (inc j) a),
    let κ := fun (i : I) (j : upperMarks i) => κF ⟨(i,j.val),j.property⟩
    ∀
    (S : ∀ i (j : upperMarks i), M₁.A.pointsOver F → (schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K F)))) (hs : ∀ i j b, πT i j (S i j b) = b)

    (betti : ChainBettiAt (Tor:=fun (i : I) (j : upperMarks i) => schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K F))) M₀ M₁ basis β₀ β W₀ W₁ π d₀ d₁ b₀ b₁ φ₀ φ₁ πT κ liftT)


    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (hp : ∀ i j, complexPointEmbedding W₁ L (b₁ (towerPoints K F L M₁.A.variety (mark i j))) =
      d₁.exp ((charts (.inl i)).q (.inl i) j))
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c g₂₀)

    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])


    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₂₁)

    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])


    (hΛ₀ : d₀.Λ = D₀.Λ) (hΛ₁ : d₁.Λ = D₁.Λ)
    (hq₀ : ∀ j, quasi (.inr (false,j)) = D₀.quasi)
    (hq₁ : ∀ j, quasi (.inr (true,j)) = D₁.quasi)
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
    (qs : ∀ i : I, quasi (.inl i) = D₁.quasi),
    let ref := (bettiPointCast (bettiComplexEq W₀ F L)).toAddMonoidHom.comp d₀.exp
    let u := (bettiPointCast (bettiComplexEq W₁ F L)).toAddMonoidHom.comp d₁.exp
    let log := fun a => Function.invFun u (complexPointEmbedding W₁ F a)
    ∀ (hμ : ∀ i j a b, algebraMap F ℂ ((κ i j ⟨S i j a + S i j b - S i j (a+b), by
        change πT i j _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) = sigmaMultiply D₁.S (log (φ₁ a)) (log (φ₁ b)) (log (φ₁ (mark i j))))
    (roots : ∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (mult : ∀ i : I, upperMarks i → ℤ) (hmark : ∀ i j, mark i j = mult i j • π j.val P₀)
    (ind : ∀ i, LinearIndependent ℤ (mark i))
    (hQ : N • Q = P₀),
    let pr₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (f ⟨(i,j.val),j.property⟩)
    let κ₀ := fun (i : I) (j : upperMarks i) =>
      (chainRootKernelRestrict mul inc f zero ex).choose ⟨(i,j.val),j.property⟩
    let x₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P
    let e := restrictPoints M₁.A.variety (fieldPointArrow K F)
    let tr := fun (i : I) (j : upperMarks i) => restrictPoints (H ⟨(i,j.val),j.property⟩) (fieldPointArrow K F)
    ∀ (s₀ : ∀ i (j : upperMarks i), schemePoints M₁.A.variety (Over.mk (𝟙 (Spec (.of K)))) →
        schemePoints (H ⟨(i,j.val),j.property⟩) (Over.mk (𝟙 (Spec (.of K)))))
    (hs₀ : ∀ i j b, pr₀ i j (s₀ i j b) = b)
    (ts : ∀ i j, tr i j (s₀ i j (pr₀ i j (x₀ i j))) = S i j (e (pr₀ i j (x₀ i j))))
    (good : ∀ x : (schemePoints Z (Over.mk (fieldSpecMap K F))), N • x = P₀ → (killedBy N (schemePoints Z (Over.mk (fieldSpecMap K F))) ≃+ TorsionCoords I N) → Prop),

    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let units := fun i j => markedCoordinate (pr₀ i j) (κ₀ i j) (s₀ i j) (hs₀ i j) (x₀ i j)
    (∀ (R : I → M₁.E.points) (z t : I → ℂ)
    (ground : ∀ i, markedGroundMap (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P =
      M₁.E.project _ (R i))
    (initial : ∀ i, restrictPoints M₁.E.total (fieldPointArrow K ℂ) (R i) = D₁.expV (z i,t i)),
    let centerValue := groundCentre units D₁.S z t q
    (∀
    (p : (schemePoints Z (Over.mk (fieldSpecMap K F))) →+ (I → M₁.E.ambientPoints F))
    (hpV : ∀ (g : F ≃ₐ[K] F) z i, p (g • z) i = g • p z i)
    (πeq : ∀ i a, π i a = M₁.E.project _ (p a i))
    (hR : ∀ i, p P₀ i = restrictPoints M₁.E.total (fieldPointArrow K F) (R i)),
    ∀ (x : (schemePoints Z (Over.mk (fieldSpecMap K F)))) (h : N • x = P₀) (c : killedBy N (schemePoints Z (Over.mk (fieldSpecMap K F))) ≃+ TorsionCoords I N),
      (∀ i, complexPointEmbedding W₁ F (φ₁ (π i x)) = u (z i / N)) → (∀ a, (c a).1 = (basis a).1) →
    let vec := vector M₀ M₁ β₀ β p
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor πT κ S hs (fun i j => liftT i j) r z (fun _ => b)
    let z₀ := z
    let base := fun a i => π i a
    let A := periodForms ((modeColumns I).trans idx.symm)
      (manyNodeSplitPeriods idx.symm Ω₀ Ω (twistLiftColumns z t) centerValue) (columnFlip ∘ idx)
    let keep := manyNodeDoubleRows P₀ x h c β₀ β idx (manyNodeDoubleGood («A₀»:=M₀.A.pointsOver F) (N:=N) base mark)
    let val := manyNodeDoubleRows P₀ x h c β₀ β idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let grid := fun x j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    (ChainDoubleInput P₀ x h c β₀ β idx Ω₀ Ω (twistLiftColumns z t) centerValue charts periods imag g₂ Y
      W₀ W₁ base mark φ₀ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ)) → good x h c)) →
    ChainRootLayer N β basis P₀ Q good := by


  intro π πT liftT κF hk κ S hs betti section_map hp
  intro D₀ compat₀ D₁ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss s₀' s₁' x₀' x₁' y₀' y₁' qs
  intro ref u log hμ roots mult hmark ind hQ
  intro pr₀ κ₀ x₀ e tr s₀ hs₀ ts good q units run
  let a := fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P
  have ordK : ∀ i, addOrderOf (a i) = 0 := by
    intro i
    have ho := chainRootActualProjectionOrder π P₀ mult mark hmark (AddMonoidHom.id _) ind i
    have hd : addOrderOf (π i P₀) ∣ addOrderOf (a i) := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      have he : π i P₀ = e (a i) := markedOrbitNatural F (r ≫ Pi.π (fun _ : I => M₁.A.variety) i) P
      have hz : addOrderOf (a i) • a i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
      rw [he, ← map_nsmul, hz, map_zero]
    rwa [ho,zero_dvd_iff] at hd
  obtain ⟨R,z,t,ord,ground,initial⟩ := M₁.chainRootGroundVector D₁ a ordK
  exact chainRootActualVector M₀ M₁ P Q basis idx g₂₀ g₃₀ g₂₁ g₃₁ f r v sq mul inc zero ex β₀ β Ω₀ Ω z t Λ quasi blocks
    d₀ d₁ b₀ b₁ φ₀ φ₁ charts periods data imag g₂ Y hi hg hY
    u₀ u₁ um per₀ per₁ perm marks mark markEq κF hk S hs betti section_map hp
    D₀ compat₀ D₁ compat₁ hΛ₀ hΛ₁ hq₀ hq₁ hz₀ hz₁ hzm ss s₀' s₁' x₀' x₁' y₀' y₁' qs
    hμ roots mult hmark hQ s₀ hs₀ ts R ord ground initial good (run R z t ground initial)
#print axioms chainRootActualMarkedVector
end
end Q484.JointCrystal
