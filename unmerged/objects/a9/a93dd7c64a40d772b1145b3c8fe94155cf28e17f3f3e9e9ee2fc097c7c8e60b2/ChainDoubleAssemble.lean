import Q484.SingleCrystal.ChainDoubleInput
open Q484.HeightFull
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem chainDoubleInput [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁] [NumberField K] [NumberField F]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (Λ η : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (η i))
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (π : I → E →+ A₁)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
    (φ₀ : A₀ →+ Point (W₀.baseChange F)) (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (charts : Idx → EllipticChart Lab) (periods : Idx → FW.Periods)
    (data : ∀ i, WindowChart (charts i) (periods i) (Λ i) (η i) i (doubleGridCurve W₀ W₁ i) F)
    (imag : K) (g₂ : Idx → K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : ∀ i, algebraMap K ℂ (g₂ i) = (charts i).g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = (charts i).Y ((charts i).q i j))
    (hq : ∀ i, complexPointEmbedding W₁ F (φ₁ (π i Q)) = (data (.inl i)).u (z i / N))
    (hm : ∀ i (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      (data (.inl i)).u (Λ (.inl i) v / N))
    (h₀ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₀ F (φ₀ (β₀.symm (v.1,v.2)).val) =
      (data (.inr (false,j))).u (Λ (.inr (false,j)) v / N))
    (h₁ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      (data (.inr (true,j))).u (Λ (.inr (true,j)) v / N))
    (mark : ∀ i, upperMarks i → A₁)
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

    (inj₀ : Function.Injective φ₀) (inj : Function.Injective φ₁)
    (hn : ∀ i j, mark i j ≠ 0)
    (hp : ∀ i j, (data i).u ((charts i).q i j) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridP W₀ W₁ mark φ₁ i j))
    (hπ : ∀ (g : F ≃ₐ[K] F) a i, g • π i a = π i (g • a))
    (hd : ∀ (g : F ≃ₐ[K] F) i j, g • mark i j = mark i j)
    (he₀ : ∀ (g : F ≃ₐ[K] F) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (equiv :
      (∀ (g : F ≃ₐ[K] F) (r : ZMod N) (a : E) (b : Fin 2 → A₀) (c : Fin 2 → A₁),
        manyNodeDoubleGood (fun x i => π i x) mark r a b c →
        ∀ i, g (vec r a b c i) = vec r (g • a) (fun j => g • b j) (fun j => g • c j) i) ∧
      (∀ (g : F ≃ₐ[K] F) (r : ZMod N) (a : E) (b : Fin 2 → A₀) (c : Fin 2 → A₁),
        manyNodeDoubleGood (fun x i => π i x) mark r a b c →
        ∀ i j, g (tor r a b c i j) = tor r (g • a) (fun j => g • b j) (fun j => g • c j) i j))
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, (ℂ × ℂ) →+ T i)
    (sectionV : ∀ i, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i c, expV i (0,c) = 0 → c = 0)
    (chart : ∀ i x y, (data i).u x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i ((data i).u x) + inc i y)
    (period : ∀ i v, expV i (Λ i v,η i v) = 0)
    (D : I → SigmaExtension (Point (W₁.baseChange F)) F)
    (log : I → Point (W₁.baseChange F) → ℂ)
    (law : ∀ i a, (data (.inl i)).u (log i a) = complexPointEmbedding W₁ F a)
    (realize : ∀ i a b c, algebraMap F ℂ (((D i).μ a b c).toMul : F) =
      sigmaMultiply (charts (.inl i)).S (log i a) (log i b) (log i c))
    (lift : ∀ i j, E →+ (D i).Point (φ₁ (mark i j)))
    (liftProj : ∀ i j a, (D i).model.π (φ₁ (mark i j)) (lift i j a) = φ₁ (π i a))
    (w : ∀ i, upperMarks i → ℂ) :
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let V := fun i => (D i).coordinates (complexPointEmbedding W₁ F) ((data (.inl i)).u) (charts (.inl i)).S (log i) (law i)
      (realize i) (data (.inl i)).fwData.sigma (data (.inl i)).exactness
    (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      (V i).value (φ₁ (mark i j)) (lift i j (basis.symm x).val) (Λ (.inl i) v / N) (q i j) =
        Complex.exp (-(η (.inl i) v * w i j) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N))) →
    (∀ i j, q i j = N • w i j) →
    (∀ i j, (V i).value (φ₁ (mark i j)) (lift i j Q) (z i / N) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j)) →
    let z₀ := z
    let base := fun a i => π i a
    let A := periodForms ((modeColumns I).trans idx.symm)
      (manyNodeSplitPeriods idx.symm Ω₀ Ω (twistLiftColumns z t) γ) (columnFlip ∘ idx)
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (manyNodeDoubleGood base mark)
    let val := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let grid := fun x j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    (∀ x : G,
      let y := curveModelDecode N P₀ Q hQ basis β₀ β (x ∘ idx.symm)
      let r := x (idx.symm .scalar)
      let z := curveModelMarked N P₀ y.1
      let a := fun j => (y.2.1 j).val
      let b := fun j => (y.2.2 j).val
      keep x →
      (∀ i, N • (sectionV i (complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
        (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) + inc i (algebraMap F ℂ (vec r z a b i))) =
        gridPeriodCount I r.val i • expV i (pureExtend (twistLiftColumns z₀ t) i 0,pureExtend (twistLiftColumns z₀ t) i 1)) ∧
      (∀ i j, tor r z a b (.inl i) j = ((lift i j z).value.toMul : F))) →
    ChainDoubleInput P₀ Q hQ basis β₀ β idx Ω₀ Ω (twistLiftColumns z t) γ charts periods imag g₂ Y
      W₀ W₁ base mark φ₀ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ) := by
  intro q V center hw init z₀ base A keep val grid links
  refine ⟨hπ,hd,he₀,he₁,equiv.1,equiv.2,?_,?_,?_,?_⟩
  · exact (IsScalarTower.algebraMap_apply K F ℂ imag).symm.trans hi
  · exact fun i => (IsScalarTower.algebraMap_apply K F ℂ (g₂ i)).symm.trans (hg i)
  · exact fun i j => (IsScalarTower.algebraMap_apply K F ℂ (Y i j)).symm.trans (hY i j)
  exact chainDoubleActual P₀ Q hQ basis β₀ β idx Ω₀ Ω z t γ Λ η blocks W₀ W₁ π proj φ₀ φ₁
    (fun i => (data i).u) hq hm h₀ h₁ mark vec tor inj₀ inj hn charts (fun i => (data i).disc)
    (fun i => (data i).aff) (fun i => (data i).zeroes) hp (fun i => (data i).hs) periods
    (fun i => (data i).fwData.zeros) expV sectionV inc vertical chart period D log law realize
    (fun i => (data (.inl i)).fwData.sigma) (fun i => (data (.inl i)).exactness)
    lift liftProj w center hw init links
#print axioms chainDoubleInput
end
end Q484.JointCrystal
