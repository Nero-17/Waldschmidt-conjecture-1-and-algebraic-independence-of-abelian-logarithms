import Q484.SingleCrystal.ChainDoubleVector
import Q484.HeightFull.RankStopSectionProjection
import Q484.SingleCrystal.ChainVectorEquivariant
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
    (M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₁.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem rankStopSectionChain 
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N) [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ) (centerValue : PairIndex I → ℂ)
    (Λ quasi : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (quasi i))
    (W₁ : WeierstrassCurve.Affine K)
    (π : I → E →+ A₁)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
    (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (quasi i) i (doubleGridCurve W₁ W₁ i) F)
    (imag : K) (g₂ : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g₂ i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = (charts i).Y ((charts i).q i j))
    (hq : ∀ i, complexPointEmbedding W₁ F (φ₁ (π i Q)) = (data (.inl i)).u (z i / N))
    (hm : ∀ i (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      (data (.inl i)).u (Λ (.inl i) v / N))
    (h₀ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      (data (.inr (false,j))).u (Λ (.inr (false,j)) v / N))
    (h₁ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      (data (.inr (true,j))).u (Λ (.inr (true,j)) v / N))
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
    (inj : Function.Injective φ₁)
    (hn : ∀ i j, mark i j ≠ 0)
    (hp : ∀ i j, (data i).u ((charts i).q i j) = complexPointEmbedding (doubleGridCurve W₁ W₁ i) F (doubleGridP W₁ W₁ mark φ₁ i j))

    (he₁ : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, (ℂ × ℂ) →+ T i)
    (sectionV : ∀ i, Point (((doubleGridCurve W₁ W₁ i).baseChange F).baseChange ℂ) → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i c, expV i (0,c) = 0 → c = 0)
    (chart : ∀ i x y, (data i).u x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i ((data i).u x) + inc i y)
    (period : ∀ i v, expV i (Λ i v,quasi i v) = 0)
    (D : I → SigmaExtension (Point (W₁.baseChange F)) F)
    (log : I → Point (W₁.baseChange F) → ℂ)
    (law : ∀ i a, (data (.inl i)).u (log i a) = complexPointEmbedding W₁ F a)
    (realize : ∀ i a b c, algebraMap F ℂ (((D i).μ a b c).toMul : F) =
      sigmaMultiply (charts (.inl i)).S (log i a) (log i b) (log i c))
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = (D i).μ (φ₁ a) (φ₁ b) (φ₁ (mark i j)))
    (w : ∀ i, upperMarks i → ℂ) :
    let lift := fun i j => ((D i).sectionLift (φ₁ (mark i j)) (πT i j) (κ i j) (S i j) (hs i j) φ₁ (hμ i j)).comp (liftT i j)
    let vec := vector M₁ M₁ β β p
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor πT κ S hs (fun i j => liftT i j) r z (fun _ => b)
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let V := fun i => (D i).coordinates (complexPointEmbedding W₁ F) ((data (.inl i)).u) (charts (.inl i)).S (log i) (law i)
      (realize i) (data (.inl i)).fwData.sigma (data (.inl i)).exactness
    (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      (V i).value (φ₁ (mark i j)) (lift i j (basis.symm x).val) (Λ (.inl i) v / N) (q i j) =
        Complex.exp (-(quasi (.inl i) v * w i j) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N))) →
    (∀ i j, q i j = N • w i j) →
    (∀ i j, (V i).value (φ₁ (mark i j)) (lift i j Q) (z i / N) (q i j) =
      Complex.exp (centerExtend centerValue (.inl i) j / N - t i / N * q i j)) →
    let z₀ := z
    let base := AddMonoidHom.pi π
    let A := periodForms ((modeColumns I).trans idx.symm)
      (manyNodeSplitPeriods idx.symm Ω₀ Ω (twistLiftColumns z t) centerValue) (columnFlip ∘ idx)
    let keep := manyNodeDoubleRows P₀ Q hQ basis β β idx (manyNodeDoubleGood («A₀»:=M₁.A.pointsOver F) (N:=N) base mark)
    let val := manyNodeDoubleRows P₀ Q hQ basis β β idx
      (manyNodeDoublePhysical W₁ W₁ base mark φ₁ φ₁ vec tor)
    let grid := fun x j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    (∀ x : G,
      let y := curveModelDecode N P₀ Q hQ basis β β (x ∘ idx.symm)
      let r := x (idx.symm .scalar)
      let z := curveModelMarked N P₀ y.1
      let a := fun j => (y.2.1 j).val
      let b := fun j => (y.2.2 j).val
      keep x →
      (∀ i, N • (sectionV i (complexPointEmbedding (doubleGridCurve W₁ W₁ i) F
        (doubleGridQ W₁ W₁ base φ₁ φ₁ z a b i)) + inc i (algebraMap F ℂ (vec r z a b i))) =
        gridPeriodCount I r.val i • expV i (pureExtend (twistLiftColumns z₀ t) i 0,pureExtend (twistLiftColumns z₀ t) i 1))) →
    (∀ a, (basis a).1 = coordinateKilledBy N I β (torsionProjection N base a)) ∧
    ChainDoubleInput P₀ Q hQ basis β β idx Ω₀ Ω (twistLiftColumns z t) centerValue charts periods imag g₂ Y
      W₁ W₁ base mark φ₁ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ) := by
  intro lift vec tor q V torsion div center z₀ base A keep val grid read
  constructor
  · intro a
    funext i
    apply β.symm.injective
    simp only [coordinateKilledBy,AddEquiv.coe_mk,AddEquiv.symm_apply_apply]
    exact Subtype.ext (proj a i).symm
  · refine chainDoubleVector M₁ M₁ P₀ Q hQ basis idx β β Ω₀ Ω z t centerValue Λ quasi blocks W₁ W₁ π proj
      φ₁ φ₁ charts periods data imag g₂ Y hi hg hY hq hm h₀ h₁ marks mark markEq p hpV πeq
      πT κ S hs liftT projT hl section_map kernel_map inj inj hn hp he₁ he₁
      expV sectionV inc vertical chart period D log law realize lift ?_ w torsion div center ?_
    · exact fun i j => rankStopSectionLift (D i) (φ₁ (mark i j)) (πT i j) (κ i j) (S i j)
        (hs i j) φ₁ (hμ i j) (liftT i j) (π i) (fun x => (projT i j x).trans (πeq i x).symm)
    · exact fun x hx => ⟨read x hx, fun _ _ => rfl⟩
#print axioms rankStopSectionChain
end
end Q484.JointCrystal
