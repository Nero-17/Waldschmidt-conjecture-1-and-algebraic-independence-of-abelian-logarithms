import Q484.SingleCrystal.ChainRootLayer
import Q484.SingleCrystal.ChainRootSeed
import Q484.SingleCrystal.ChainDoubleVector
import Q484.SingleCrystal.WindowBettiPeriod
open Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₀ M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₀.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable
    (P₀ Q : E)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem chainRootInput (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N) [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ) (centerValue : PairIndex I → ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (π : I → E →+ A₁)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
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
    (πeq : ∀ i a, π i a = M₁.E.project _ (p a i))
    {Tor : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (Tor i j)]
    [∀ i j, DistribMulAction (F ≃ₐ[K] F) (Tor i j)]
    (πT : ∀ i j, Tor i j →+ M₁.A.pointsOver F) (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
    (S : ∀ i j, M₁.A.pointsOver F → Tor i j) (hs : ∀ i j b, πT i j (S i j b) = b)
    (liftT : ∀ i j, E →+ Tor i j)
    (projT : ∀ i j z, πT i j (liftT i j z) = M₁.E.project _ (p z i))
    (hl : ∀ (g : F ≃ₐ[K] F) i j z, liftT i j (g • z) = g • liftT i j z)
    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[K] F) i j (x y : (πT i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) 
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
    (lift : ∀ i j, E →+ D.Point (φ₁ (mark i j)))
    (liftProj : ∀ i j a, D.model.π (φ₁ (mark i j)) (lift i j a) = φ₁ (π i a))
    (ker : ∀ x, (∀ i, π i x = 0) → (∀ i j, lift i j x = 0) →
      ∃! y, (∀ i, π i y = 0) ∧ (∀ i j, lift i j y = 0) ∧ N • y = x)
    (sur : ∀ (a : I → A₁) (b : ∀ i j, D.model.H (φ₁ (mark i j))),
      (∀ i j, D.model.π (φ₁ (mark i j)) (b i j) = φ₁ (a i)) →
      ∃ x, (∀ i, π i x = a i) ∧ ∀ i j, lift i j x = b i j)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hroot : algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (col : ∀ x, (basis x).1 = 0 → ∀ i j, lift i j x.val =
      D.model.j (φ₁ (mark i j)) (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val)
    (w : ∀ i, upperMarks i → ℂ) (a : ∀ i, upperMarks i → Point (W₁.baseChange F))
    (ha : ∀ i j, N • a i j = φ₁ (mark i j)) (hw : ∀ i j, complexPointEmbedding W₁ F (a i j) = u (w i j))

    (hQ : N • Q = P₀) (onto : Function.Surjective u)
    (hP : ∀ i, complexPointEmbedding W₁ F (φ₁ (π i P₀)) = u (z i))
    (good : ∀ x : E, N • x = P₀ → (killedBy N E ≃+ TorsionCoords I N) → Prop) :
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let V := D.coordinates (complexPointEmbedding W₁ F) u S₁ log law realize sigma exactness
    (∀ i j, q i j = N • w i j) →
    (∀ i j, V.value (φ₁ (mark i j)) (lift i j P₀) (z i) (q i j) =
      Complex.exp (centerExtend centerValue (.inl i) j - t i * q i j)) →
    (∀ (x : E) (h : N • x = P₀) (c : killedBy N E ≃+ TorsionCoords I N),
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
    ((∀ key : G,
      let y := curveModelDecode N P₀ x h c β₀ β (key ∘ idx.symm)
      let r := key (idx.symm .scalar)
      let z := curveModelMarked N P₀ y.1
      let a := fun j => (y.2.1 j).val
      let b := fun j => (y.2.2 j).val
      keep key →
      (∀ i, N • (sectionV i (complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
        (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) + inc i (algebraMap F ℂ (vec r z a b i))) =
        gridPeriodCount I r.val i • expV i (pureExtend (twistLiftColumns z₀ t) i 0,pureExtend (twistLiftColumns z₀ t) i 1)) ∧
      (∀ i j, tor r z a b (.inl i) j = ((lift i j z).value.toMul : F))) →
    (ChainDoubleInput P₀ x h c β₀ β idx Ω₀ Ω (twistLiftColumns z t) centerValue charts periods imag g₂ Y
      W₀ W₁ base mark φ₀ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ))) → good x h c) →
    ChainRootLayer N β basis P₀ Q good := by
  intro q V hn base nextStep
  have hβ (v : ℤ × ℤ) : complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) = u (d₁.Λ v / N) := by
    rw [hU]
    exact windowBettiPeriod W₁ M₁.A.variety b₁ d₁ β match₁ φ₁ cast₁ v
  have hmark (i : I) (j : upperMarks i) :
      (data (.inl i)).u ((charts (.inl i)).q (.inl i) j) = complexPointEmbedding W₁ F (φ₁ (mark i j)) := by
    rw [um,← hp i j,← cast₁,bettiComplexPoint]

  obtain ⟨seed,hseed,hq⟩ := chainRootSeed N φ₁ π β basis hβ proj P₀ Q hQ z onto exactness hP
  refine ChainRootLayer.of_seed seed hseed (.mk D.model V φ₁ π mark lift liftProj ker sur root hβ hroot proj col
    z t centerValue q w a (fun i j => by rw [← us i]; exact (hmark i j).symm) hq ha hw hn base ?_)
  intro x c h hx rows cols center init
  apply nextStep x h c (fun i => by rw [hx]; exact hq i) rows
  have pr (a : killedBy N E) (i : I) : π i a.val = (β.symm ((c a).1 i)).val := by
    rw [rows]; exact proj a i
  have law' (i : I) (a) : (data (.inl i)).u (log a) = complexPointEmbedding W₁ F a := by rw [us]; exact law a
  have real' (i : I) (a b c) : algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply (charts (.inl i)).S (log a) (log b) (log c) := by rw [ss]; exact realize a b c
  have values (i : I) (j : upperMarks i) (y : E) (r b : ℂ) :
      (D.coordinates (complexPointEmbedding W₁ F) (data (.inl i)).u (charts (.inl i)).S log
        (law' i) (real' i) (data (.inl i)).fwData.sigma (data (.inl i)).exactness).value
          (φ₁ (mark i j)) (lift i j y) r b = V.value (φ₁ (mark i j)) (lift i j y) r b := by
    change algebraMap F ℂ ((lift i j y).value.toMul : F) * sigmaInverse (charts (.inl i)).S r b =
        algebraMap F ℂ ((lift i j y).value.toMul : F) * sigmaInverse S₁ r b
    rw [ss]
  refine chainDoubleVector M₀ M₁ P₀ x h c idx β₀ β Ω₀ Ω z t centerValue Λ quasi blocks W₀ W₁ π pr
    φ₀ φ₁ charts periods data imag g₂ Y hi hg hY ?_ ?_ ?_ ?_ marks mark markEq p hpV πeq
    πT κ S hs liftT projT hl section_map kernel_map inj₀ inj ?_ ?_ he₀ he₁
    expV sectionV inc vertical chart period (fun _ => D) (fun _ => log) law' real' lift liftProj w ?_ hn ?_
  · intro i
    rw [us,hx]; exact hq i
  · intro i v
    rw [um,perm]
    exact windowBettiPeriod W₁ M₁.A.variety b₁ d₁ β match₁ φ₁ cast₁ v
  · intro j v
    rw [u₀,per₀]
    exact windowBettiPeriod W₀ M₀.A.variety b₀ d₀ β₀ match₀ φ₀ cast₀ v
  · intro j v
    rw [u₁,per₁]
    exact windowBettiPeriod W₁ M₁.A.variety b₁ d₁ β match₁ φ₁ cast₁ v
  · intro i j h
    apply (charts (.inl i)).hq (.inl i) j
    apply ((data (.inl i)).zeroes _).mpr
    rw [hmark,h,map_zero,map_zero]
  · rintro (i|a) j
    · exact hmark i j
    · exact Empty.elim j

  · intro i j y v hv
    rw [show Λ (.inl i) v = d₁.Λ v by rw [perm],show quasi (.inl i) v = η₁ v by rw [qs]]
    exact (values i j _ _ _).trans (center i j y v hv)
  · intro i j
    exact (values i j _ _ _).trans (init i j)
#print axioms chainRootInput
end
end Q484.JointCrystal
