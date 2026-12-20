import Q484.SingleCrystal.ChainDoubleGrid
import Q484.SingleCrystal.ChainDoubleTor
import Q484.SingleCrystal.ChainDoubleRowsSecond
open Q484.Height.PointBiextension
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
theorem chainDoubleActual [Fintype I]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (Λ η : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (η i))
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (π : I → E →+ A₁)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
    (φ₀ : A₀ →+ Point (W₀.baseChange F)) (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (u : ∀ i, ℂ →+ Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ))
    (hq : ∀ i, complexPointEmbedding W₁ F (φ₁ (π i Q)) = u (.inl i) (z i / N))
    (hm : ∀ i (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      u (.inl i) (Λ (.inl i) v / N))
    (h₀ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₀ F (φ₀ (β₀.symm (v.1,v.2)).val) =
      u (.inr (false,j)) (Λ (.inr (false,j)) v / N))
    (h₁ : ∀ j (v : ℤ × ℤ), complexPointEmbedding W₁ F (φ₁ (β.symm (v.1,v.2)).val) =
      u (.inr (true,j)) (Λ (.inr (true,j)) v / N))
    (mark : ∀ i, upperMarks i → A₁)
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)

    (inj₀ : Function.Injective φ₀) (inj : Function.Injective φ₁)
    (hn : ∀ i j, mark i j ≠ 0)
    (charts : Idx → EllipticChart Lab)
    {f : Idx → ℂ → ℂ} (disc : ∀ i, SlopeDisc (charts i).S (f i) (charts i).X (charts i).Y (charts i).ζ ⊤)
    (aff : ∀ i t, (charts i).S t ≠ 0 → ∃ he, u i t = Point.some ((charts i).X t) ((charts i).Y t/2) he)
    (zeroes : ∀ i z, (charts i).S z = 0 ↔ u i z = 0)
    (hp : ∀ i j, u i ((charts i).q i j) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F (doubleGridP W₀ W₁ mark φ₁ i j))
    (hs : ∀ i j, (charts i).s i j = -2 * (charts i).X ((charts i).q i j) / (charts i).Y ((charts i).q i j))
    (periods : Idx → FW.Periods)
    (zeros : ∀ i z, (charts i).S z = 0 → ∃ k, z = FW.period (periods i) k) 
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, (ℂ × ℂ) →+ T i)
    (sectionV : ∀ i, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i c, expV i (0,c) = 0 → c = 0)
    (chart : ∀ i x y, u i x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i (u i x) + inc i y)
    (period : ∀ i v, expV i (Λ i v,η i v) = 0)
    (D : I → SigmaExtension (Point (W₁.baseChange F)) F)
    (log : I → Point (W₁.baseChange F) → ℂ)
    (law : ∀ i a, u (.inl i) (log i a) = complexPointEmbedding W₁ F a)
    (realize : ∀ i a b c, algebraMap F ℂ (((D i).μ a b c).toMul : F) =
      sigmaMultiply (charts (.inl i)).S (log i a) (log i b) (log i c))
    (sigma : ∀ i : I, SigmaPeriods (charts (.inl i)).S (Λ (.inl i)) (η (.inl i)))
    (exactness : ∀ i z, u (.inl i) z = 0 ↔ ∃ a, Λ (.inl i) a = z)
    (lift : ∀ i j, E →+ (D i).Point (φ₁ (mark i j)))
    (liftProj : ∀ i j a, (D i).model.π (φ₁ (mark i j)) (lift i j a) = φ₁ (π i a))
    (w : ∀ i, upperMarks i → ℂ) :
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let V := fun i => (D i).coordinates (complexPointEmbedding W₁ F) (u (.inl i)) (charts (.inl i)).S (log i) (law i)
      (realize i) (sigma i) (exactness i)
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
    (∀ x, keep x → GridManyValues (algebraMap F ℂ) (val x) A charts (grid x)) ∧
    (∀ y : Multiplicative G, (∀ i, ∀ t ∈ hpPoleMarks (charts i) i, ∀ k,
      A.z i (hpComplexCenter y) - t ≠ FW.period (periods i) k) → keep y.toAdd) := by
  intro q V center hw init z₀ base A keep val grid links
  apply chainDoubleGrid P₀ Q hQ basis β₀ β idx Ω₀ Ω z t γ Λ η blocks W₀ W₁ π proj φ₀ φ₁ u hq hm h₀ h₁
    mark vec tor inj₀ inj hn charts disc aff zeroes hp hs periods zeros
  intro x y r Z a b p hx
  obtain ⟨divi,read⟩ := links x hx
  constructor
  · exact chainDoubleRowsSecond idx.symm Ω₀ Ω γ Λ η blocks z t x W₀ W₁ base mark φ₀ φ₁ vec Z a b
      (fun _ h => fun he => h (inj₀ (he.trans (map_zero φ₀).symm)))
      (fun _ h => fun he => h (inj (he.trans (map_zero φ₁).symm)))
      hx charts u expV sectionV inc vertical chart period
      (chainDoublePoint P₀ Q hQ basis β₀ β idx Ω₀ Ω z t γ Λ η blocks W₀ W₁ π proj φ₀ φ₁ u hq hm h₀ h₁ x) divi
  · refine chainDoubleTor idx.symm Ω₀ Ω z t γ Λ η blocks P₀ Q hQ basis β₀ β charts tor D
      (complexPointEmbedding W₁ F) (fun i => u (.inl i)) log law realize sigma exactness
      (fun i j => φ₁ (mark i j)) lift w (fun i j => (hp (.inl i) j).symm) ?_ ?_ center hw init x read
    · intro i j
      rw [liftProj]; exact hq i
    · intro i j l v' he
      rw [liftProj,proj,AddEquiv.apply_symm_apply,← he]; exact hm i v'
#print axioms chainDoubleActual
end
end Q484.JointCrystal
