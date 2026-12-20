import Q484.SingleCrystal.ChainRootInput
import Q484.SingleCrystal.ChainRootFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
variable {I F K : Type} [LinearOrder I] [Fintype I]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₀ M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₀.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable {Ext : Over (Spec (.of K))} [GrpObj Ext] [IsCommMonObj Ext]
    {Z : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (Z j)] [∀ j, IsCommMonObj (Z j)]
local notation "E" => (schemePoints Ext (Over.mk (fieldSpecMap K F)))
local notation "pair(" i "," j ")" => (Subtype.mk (i,Subtype.val j) (Subtype.property j) : PairIndex I)
variable
    (P₀ Q : E)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
private lemma fibreSub {H T : Type} [AddCommGroup H] [AddCommGroup T] (p : T →+ H) (s : H → T) (hs : ∀ a, p (s a) = a) (a b : H) :
    s a + s b - s (a+b) ∈ p.ker := by
  change p _ = 0
  rw [map_sub,map_add,hs,hs,hs,sub_self]

set_option trace.Elab.command true in
theorem chainRootFibreInput (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ) (centerValue : PairIndex I → ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (W₀ W₁ : WeierstrassCurve.Affine K)

    (f : ∀ j, Z j ⟶ M₁.A.variety)
    (a₀ : Ext ⟶ (∏ᶜ fun _ : I => M₁.A.variety)) (a₁ : Ext ⟶ (∏ᶜ Z))
    (sq : IsPullback a₀ a₁ (fibreBaseArrow I M₁.A.variety) (fibreTupleArrow f))
    [∀ j, IsMonHom (f j)] [∀ i, IsMonHom (a₀ ≫ Pi.π (fun _ : I => M₁.A.variety) i)]
    [∀ j, IsMonHom (a₁ ≫ Pi.π Z j)]
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    [Normal K F] [IsGalois F L] [Normal K L]
    (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W₁ L)
    (b₀ : M₀.A.pointsOver L ≃+ Point (W₀.baseChange L))
    (b₁ : M₁.A.pointsOver L ≃+ Point (W₁.baseChange L))
    (φ₀ : A₀ →+ Point (W₀.baseChange F)) (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (inj₀ : Function.Injective φ₀) (inj : Function.Injective φ₁)
    (cast₀ : ∀ y, Point.map (W' := W₀) (IsScalarTower.toAlgHom K F L) (φ₀ y) = b₀ (towerPoints K F L M₀.A.variety y))
    (cast₁ : ∀ y, Point.map (W' := W₁) (IsScalarTower.toAlgHom K F L) (φ₁ y) = b₁ (towerPoints K F L M₁.A.variety y))
    (he₀ : ∀ (g : F ≃ₐ[K] F) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (match₀ : ∀ y, β₀ y = d₀.basis N (NeZero.ne _) (torsionProjection N
      (b₀.toAddMonoidHom.comp (towerPoints K F L M₀.A.variety)) y))
    (match₁ : ∀ y, β y = d₁.basis N (NeZero.ne _) (torsionProjection N
      (b₁.toAddMonoidHom.comp (towerPoints K F L M₁.A.variety)) y))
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
    (p : E →+ (I → M₁.E.ambientPoints F))
    (hpV : ∀ (g : F ≃ₐ[K] F) z i, p (g • z) i = g • p z i)
    (hp : ∀ i j, complexPointEmbedding W₁ L (b₁ (towerPoints K F L M₁.A.variety (mark i j))) =
      d₁.exp ((charts (.inl i)).q (.inl i) j))
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, (ℂ × ℂ) →+ T i)
    (sectionV : ∀ i, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i c, expV i (0,c) = 0 → c = 0)
    (chart : ∀ i x y, (data i).u x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i ((data i).u x) + inc i y)
    (period : ∀ i v, expV i (Λ i v,quasi i v) = 0)

    (D : SigmaExtension (Point (W₁.baseChange F)) F)
    (log : Point (W₁.baseChange F) → ℂ)
    (u : ℂ →+ Point ((W₁.baseChange F).baseChange ℂ))
    (S₁ : ℂ → ℂ) (η₁ : ℤ × ℤ →+ ℂ)
    (us : ∀ i, (data (.inl i)).u = u) (ss : ∀ i : I, (charts (.inl i)).S = S₁)
    (qs : ∀ i : I, quasi (.inl i) = η₁)
    (hU : ∀ v, u (d₁.Λ v / N) = bettiPointCast (bettiComplexEq W₁ F L) (d₁.exp (d₁.Λ v / N)))
    (law : ∀ a, u (log a) = complexPointEmbedding W₁ F a)
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S₁ (log a) (log b) (log c))
    (sigma : SigmaPeriods S₁ d₁.Λ η₁)
    (exactness : ∀ x, u x = 0 ↔ ∃ v, d₁.Λ v = x)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hroot : algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (w : ∀ i, upperMarks i → ℂ) (a : ∀ i, upperMarks i → Point (W₁.baseChange F))
    (ha : ∀ i j, N • a i j = φ₁ (mark i j)) (hw : ∀ i j, complexPointEmbedding W₁ F (a i j) = u (w i j))

    (hQ : N • Q = P₀) (onto : Function.Surjective u)
    (good : ∀ x : E, N • x = P₀ → (killedBy N E ≃+ TorsionCoords I N) → Prop) :

    let π := fun i => mapFieldPoints (L:=F) (a₀ ≫ Pi.π (fun _ : I => M₁.A.variety) i)
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (f (pair(i,j)))
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (a₁ ≫ Pi.π Z (pair(i,j)))
    ∀ (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
      (S : ∀ (i : I) (j : upperMarks i), A₁ → schemePoints (Z (pair(i,j))) (Over.mk (fieldSpecMap K F)))
      (hs : ∀ i j b, πT i j (S i j b) = b)
      (cocycle : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), fibreSub (πT i j) (S i j) (hs i j) a b⟩ = D.μ (φ₁ a) (φ₁ b) (φ₁ (mark i j)))
    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[K] F) i j (x y : (πT i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) 
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
    (πeq : ∀ i a, π i a = M₁.E.project _ (p a i))
    (hP : ∀ i, complexPointEmbedding W₁ F (φ₁ (π i P₀)) = u (z i)),
    let lift := fun (i : I) (j : upperMarks i) =>
      (D.sectionLift (φ₁ (mark i j)) _ (κ i j) (S i j) (hs i j) φ₁ (cocycle i j)).comp (liftT i j)
    (∀ x : killedBy N E, (basis x).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j x.val =
      D.model.j (φ₁ (mark i j)) (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val) →
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let V := D.coordinates (complexPointEmbedding W₁ F) u S₁ log law realize sigma exactness
    (∀ i j, q i j = N • w i j) →
    (∀ i j, V.value (φ₁ (mark i j)) (lift i j P₀) (z i) (q i j) =
      Complex.exp (centerExtend centerValue (.inl i) j - t i * q i j)) →
    (∀ (x : E) (h : N • x = P₀) (c : killedBy N E ≃+ TorsionCoords I N),
      (∀ i, complexPointEmbedding W₁ F (φ₁ (π i x)) = u (z i / N)) → (∀ a, (c a).1 = (basis a).1) →
    let vec := vector M₀ M₁ β₀ β p
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor (Z:=E) (J:=upperMarks (I:=I)) (T:=fun i j => schemePoints (Z (pair(i,j))) (Over.mk (fieldSpecMap K F))) πT κ S hs (fun i j => liftT i j) r z (fun _ => b)
    let z₀ := z
    let base := fun a i => π i a
    let A := periodForms ((modeColumns I).trans idx.symm)
      (manyNodeSplitPeriods idx.symm Ω₀ Ω (twistLiftColumns z t) centerValue) (columnFlip ∘ idx)
    let keep := manyNodeDoubleRows P₀ x h c β₀ β idx (manyNodeDoubleGood («A₀»:=M₀.A.pointsOver F) (N:=N) base mark)
    let val := manyNodeDoubleRows P₀ x h c β₀ β idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let grid := fun x j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    ((∀ key : G,
      let y := curveModelDecode N P₀ x h c β₀ β (key ∘ idx.symm)
      let r := key (idx.symm .scalar)
      let z := curveModelMarked N P₀ y.1
      let a := fun j => (y.2.1 j).val
      let b := fun j => (y.2.2 j).val
      keep key →
      (∀ i, N • (sectionV i (complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
        (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) + inc i (algebraMap F ℂ (vec r z a b i))) =
        gridPeriodCount I r.val i • expV i (pureExtend (twistLiftColumns z₀ t) i 0,pureExtend (twistLiftColumns z₀ t) i 1))) →
    (ChainDoubleInput P₀ x h c β₀ β idx Ω₀ Ω (twistLiftColumns z t) centerValue charts periods imag g₂ Y
      W₀ W₁ base mark φ₀ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ))) → good x h c) →
    ChainRootLayer N β basis P₀ Q good := by

  intro π πT liftT κ S hs cocycle section_map kernel_map proj πeq hP lift col q V hn base nextStep
  obtain ⟨liftProj,ker,sur⟩ := chainRootFibre N f a₀ a₁ sq D φ₁ mark κ S hs cocycle
  have projT (i : I) (j : upperMarks i) (y : E) :
      πT i j (liftT i j y) = M₁.E.project _ (p y i) :=
    ((schemeFibreEquiv (L:=F) f a₀ a₁ sq y).property (pair(i,j))).trans (πeq i y)
  refine chainRootInput (Tor:=fun i j => schemePoints (Z (pair(i,j))) (Over.mk (fieldSpecMap K F))) M₀ M₁ P₀ Q basis idx β₀ β Ω₀ Ω z t centerValue Λ quasi blocks W₀ W₁ π proj
    d₀ d₁ b₀ b₁ φ₀ φ₁ inj₀ inj cast₀ cast₁ he₀ he₁ match₀ match₁ charts periods data imag g₂ Y hi hg hY
    u₀ u₁ um per₀ per₁ perm marks mark markEq p hpV πeq πT κ S hs liftT projT
    (fun g i j y => mapFieldPoints_smul _ g y) section_map kernel_map hp expV sectionV inc vertical chart period
    D log u S₁ η₁ us ss qs hU law realize sigma exactness lift liftProj ker sur root hroot col w a ha hw hQ onto hP
    good hn base ?_
  intro x h c hx rows vec tor z₀ base' A keep val grid step
  apply nextStep x h c hx rows
  intro hv
  apply step
  intro key y r z' a' b' kept
  exact ⟨hv key kept,fun _ _ => rfl⟩
#print axioms chainRootFibreInput
end
end Q484.JointCrystal
