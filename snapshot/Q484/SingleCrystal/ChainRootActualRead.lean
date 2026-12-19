import Q484.SingleCrystal.ChainRootRead
import Q484.SingleCrystal.ChainRootAxisRead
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
    [Field K] [Field F] [Algebra K F] [Algebra F ℂ] {N : ℕ} [NeZero N]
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
open Q484.Height.MarkedUnit
open Q484.Local AlgebraicGeometry Q484.AddChange Q484.Projection.ProjectiveChart
variable (g₂₀ g₃₀ g₂₁ g₃₁ : K)
local notation "W₀" => (markedShort g₂₀ g₃₀)
local notation "W₁" => (markedShort g₂₁ g₃₁)
theorem chainRootActualRead (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N) [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (π : I → E →+ A₁)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    [Normal K F] [IsGalois F L] [Normal K L]
    (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W₁ L)
    (b₀ : M₀.A.pointsOver L ≃+ Point ((W₀).baseChange L))
    (b₁ : M₁.A.pointsOver L ≃+ Point ((W₁).baseChange L))
    (φ₀ : A₀ →+ Point ((W₀).baseChange F)) (φ₁ : A₁ →+ Point ((W₁).baseChange F))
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
    (pr : ∀ i j z, πT i j (liftT i j z) = π i z)
    (hl : ∀ (g : F ≃ₐ[K] F) i j z, liftT i j (g • z) = g • liftT i j z)
    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[K] F) i j (x y : (πT i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) 
    (hp : ∀ i j, complexPointEmbedding W₁ L (b₁ (towerPoints K F L M₁.A.variety (mark i j))) =
      d₁.exp ((charts (.inl i)).q (.inl i) j))
    (D₀ : MarkedArchClassical M₀.E M₀.e M₀.s M₀.c g₂₀)
    (ρ₀ : M₀.A.pointsOver ℂ ≃+ Point (((W₀).baseChange F).baseChange ℂ))
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (deg₀ : M₀.E.degree = 1)
    (hcast₀ : ∀ y, ρ₀ (restrictPoints M₀.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding W₀ F (φ₀ y))
    (D₁ : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₂₁)
    (ρ₁ : M₁.A.pointsOver ℂ ≃+ Point (((W₁).baseChange F).baseChange ℂ))
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (deg₁ : M₁.E.degree = 1)
    (hcast₁ : ∀ y, ρ₁ (restrictPoints M₁.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding W₁ F (φ₁ y))
    (log : Point ((W₁).baseChange F) → ℂ)
    (u : ℂ →+ Point (((W₁).baseChange F).baseChange ℂ))
    (S₁ : ℂ → ℂ) (η₁ : ℤ × ℤ →+ ℂ)
    (us : ∀ i, (data (.inl i)).u = u) (ss : ∀ i : I, (charts (.inl i)).S = S₁)
    (qs : ∀ i : I, quasi (.inl i) = η₁)
    (hU : ∀ v, u (d₁.Λ v / N) = bettiPointCast (bettiComplexEq W₁ F L) (d₁.exp (d₁.Λ v / N)))
    (law : ∀ a, u (log a) = complexPointEmbedding W₁ F a)

    (A X Y₁ ζ : ℂ → ℂ) (disc : SlopeDisc S₁ A X Y₁ ζ ⊤)
    (zeros : ∀ z, S₁ z = 0 ↔ u z = 0)
    (g : F) (X₀ Y₀ : Point ((W₁).baseChange F) → F)
    (hx : ∀ a z, u z = complexPointEmbedding W₁ F a → a ≠ 0 → algebraMap F ℂ (X₀ a) = X z)
    (hy : ∀ a z, u z = complexPointEmbedding W₁ F a → a ≠ 0 → algebraMap F ℂ (Y₀ a) = Y₁ z)
    (ode : ∀ z, S₁ z ≠ 0 → deriv Y₁ z = 6 * X z ^ 2 - algebraMap F ℂ g / 2)
    (sigma : SigmaPeriods S₁ d₁.Λ η₁)
    (exactness : ∀ x, u x = 0 ↔ ∃ v, d₁.Λ v = x)

    (joint : ∀ x, (∀ i, π i x = 0) → (∀ i j, liftT i j x = 0) → x = 0)
    (pull : ∀ (a : I → A₁) (b : ∀ i j, Tor i j), (∀ i j, πT i j (b i j) = a i) →
      ∃ x, (∀ i, π i x = a i) ∧ ∀ i j, liftT i j x = b i j)
    (hμ : ∀ i j a b, algebraMap F ℂ ((κ i j ⟨S i j a + S i j b - S i j (a+b), by
        change πT i j _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) = sigmaMultiply S₁ (log (φ₁ a)) (log (φ₁ b)) (log (φ₁ (mark i j))))
    (roots : ∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (mult : ∀ i : I, upperMarks i → ℤ) (hmark : ∀ i j, mark i j = mult i j • π j.val P₀)
    (hQ : N • Q = P₀) (onto : Function.Surjective u)
    (hP : ∀ i, complexPointEmbedding W₁ F (φ₁ (π i P₀)) = u (z i))
    {H₀ : Type} [AddCommGroup H₀]
    {T₀ : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T₀ i j)]
    (pr₀ : ∀ i j, T₀ i j →+ H₀) (κ₀ : ∀ i j, (pr₀ i j).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i j, H₀ → T₀ i j) (hs₀ : ∀ i j b, pr₀ i j (s₀ i j b) = b)
    (x₀ : ∀ i j, T₀ i j) (e : H₀ →+ A₁) (tr : ∀ i j, T₀ i j →+ Tor i j)
    (tx : ∀ i j, tr i j (x₀ i j) = liftT i j P₀)
    (tp : ∀ i j b, e (pr₀ i j b) = πT i j (tr i j b))
    (tk : ∀ i j v, tr i j ((κ₀ i j).symm (Additive.ofMul v)).val =
      ((κ i j).symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom v))).val)
    (ts : ∀ i j, tr i j (s₀ i j (pr₀ i j (x₀ i j))) = S i j (e (pr₀ i j (x₀ i j))))
    (R : I → M₁.E.points) (hR : ∀ i, p P₀ i = restrictPoints M₁.E.total (fieldPointArrow K F) (R i))
    (initial : ∀ i, restrictPoints M₁.E.total (fieldPointArrow K ℂ) (R i) = D₁.expV (z i,t i))
    (good : ∀ x : E, N • x = P₀ → (killedBy N E ≃+ TorsionCoords I N) → Prop) :

    let expV : ∀ i : Idx, (ℂ × ℂ) →+ (row M₀ M₁ i).E.ambientPoints ℂ := fun i => match i with
      | .inl _ => D₁.expV
      | .inr (false,_) => D₀.expV
      | .inr (true,_) => D₁.expV
    let sectionV : ∀ i : Idx, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → (row M₀ M₁ i).E.ambientPoints ℂ := fun i => match i with
      | .inl _ => fun x => vectorLocalAtZero M₁.E M₁.e M₁.s (ρ₁.symm x)
      | .inr (false,_) => fun x => vectorLocalAtZero M₀.E M₀.e M₀.s (ρ₀.symm x)
      | .inr (true,_) => fun x => vectorLocalAtZero M₁.E M₁.e M₁.s (ρ₁.symm x)
    let inc : ∀ i : Idx, ℂ →+ (row M₀ M₁ i).E.ambientPoints ℂ := fun i => match i with
      | .inl _ => vectorPairMap M₁.E (algebraMap K ℂ) (fun _ => M₁.c)
      | .inr (false,_) => vectorPairMap M₀.E (algebraMap K ℂ) (fun _ => M₀.c)
      | .inr (true,_) => vectorPairMap M₁.E (algebraMap K ℂ) (fun _ => M₁.c)
    (∀ i x y, (data i).u x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i ((data i).u x) + inc i y) →
    (∀ i v, expV i (Λ i v,quasi i v) = 0) →
    (∀ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N) →
      ∀ x : killedBy N E, (basis x).1 = 0 → ∀ i j,
      liftT i j x.val = ((κ i j).symm (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val).val) →
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let units := fun i j => markedCoordinate (pr₀ i j) (κ₀ i j) (s₀ i j) (hs₀ i j) (x₀ i j)
    let centerValue := groundCentre units S₁ z t q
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
    (ChainDoubleInput P₀ x h c β₀ β idx Ω₀ Ω (twistLiftColumns z t) centerValue charts periods imag g₂ Y
      W₀ W₁ base mark φ₀ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ)) → good x h c) →
    ChainRootLayer N β basis P₀ Q good := by


  intro expV sectionV inc chart period
  have vertical : ∀ i c, expV i (0,c) = 0 → c = 0 := by
    rintro (i | ⟨(_ | _),j⟩)
    · exact D₁.vertical
    · exact D₀.vertical
    · exact D₁.vertical
  obtain ⟨hm,hb⟩ := M₁.chainRootAxisRead D₁ g₃₁ φ₁ inj compat₁ deg₁ ρ₁ hcast₁ β R z t initial
  have ha := M₀.chainRootPureAxis D₀ g₃₀ φ₀ inj₀ compat₀ deg₀ ρ₀ hcast₀ β₀
  exact chainRootRead M₀ M₁ P₀ Q basis idx β₀ β Ω₀ Ω z t Λ quasi blocks W₀ W₁ π proj
    d₀ d₁ b₀ b₁ φ₀ φ₁ inj₀ inj cast₀ cast₁ he₀ he₁ match₀ match₁ charts periods data imag g₂ Y hi hg hY
    u₀ u₁ um per₀ per₁ perm marks mark markEq p hpV πeq πT κ S hs liftT pr hl section_map kernel_map hp
    expV sectionV inc vertical chart period log u S₁ η₁ us ss qs hU law A X Y₁ ζ disc zeros g X₀ Y₀ hx hy ode
    sigma exactness joint pull hμ roots mult hmark hQ onto hP pr₀ κ₀ s₀ hs₀ x₀ e tr tx tp tk ts R hR good hm (fun _ => ha) (fun _ => hb)
#print axioms chainRootActualRead
end
end Q484.JointCrystal
