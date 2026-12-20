import Q484.SingleCrystal.ChainDoublePoint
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
theorem chainDoubleGrid [Fintype I]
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
    (zeros : ∀ i z, (charts i).S z = 0 → ∃ k, z = FW.period (periods i) k) :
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
      let p := grid x
      (keep x →
       (∀ i, algebraMap F ℂ (vec r z a b i) = A.t i p - (charts i).ζ (A.z i p)) ∧
       ∀ i j, algebraMap F ℂ (tor r z a b i j) * sigmaInverse (charts i).S (A.z i p) ((charts i).q i j) =
        Complex.exp (A.γ i j p - A.t i p * (charts i).q i j))) →
    (∀ x, keep x → GridManyValues (algebraMap F ℂ) (val x) A charts (grid x)) ∧
    (∀ y : Multiplicative G, (∀ i, ∀ t ∈ hpPoleMarks (charts i) i, ∀ k,
      A.z i (hpComplexCenter y) - t ≠ FW.period (periods i) k) → keep y.toAdd) := by
  intro base A keep val grid links
  apply chainDoubleRows P₀ Q hQ basis β₀ β idx W₀ W₁ base mark φ₀ φ₁ vec tor
    (fun _ hx => fun he => hx (inj₀ (he.trans (map_zero φ₀).symm))) (fun _ hx => fun he => hx (inj (he.trans (map_zero φ₁).symm)))
    inj (map_neg φ₁) hn (map_zero φ₀) (map_zero φ₁) charts A disc u aff zeroes hp hs periods zeros
  intro x y r Z a b p
  refine ⟨chainDoublePoint P₀ Q hQ basis β₀ β idx Ω₀ Ω z t γ Λ η blocks W₀ W₁ π proj φ₀ φ₁ u hq hm h₀ h₁ x,?_⟩
  intro hx
  exact ⟨chainDoubleScalar idx.symm Ω₀ Ω (twistLiftColumns z t) γ x,links x hx⟩
#print axioms chainDoubleGrid
end
end Q484.JointCrystal
