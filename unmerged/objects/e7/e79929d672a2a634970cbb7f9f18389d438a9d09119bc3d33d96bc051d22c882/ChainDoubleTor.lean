import Q484.SingleCrystal.ChainDoubleCenter
import Q484.SingleCrystal.ChainDoubleCoordinates
import Q484.HeightFull.SigmaExtensionFrame
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Height.PointBiextension Q484.Height.ComplexFactor
open Q484.Height.MarkedProjection Q484.FourierCut Q484.Mixed Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {A C F E I A₀ A₁ : Type} [AddCommGroup A] [AddCommGroup C] [Field F] [Algebra F ℂ]
    [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁] [LinearOrder I] {N d : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Lab" => Labels (upperMarks (I := I))
theorem chainDoubleTor
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (Λ η : Idx → ℤ × ℤ →+ ℂ)
    (blocks : ∀ i, manyNodeSplitOmega Ω₀ Ω i = twistPeriods (Λ i) (η i))
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (charts : Idx → EllipticChart Lab)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → F)
    (D : I → SigmaExtension A F) (ι : A →+ C) (u : I → ℂ →+ C)
    (log : I → A → ℂ) (law : ∀ i a, u i (log i a) = ι a)
    (realize : ∀ i a b c, algebraMap F ℂ (((D i).μ a b c).toMul : F) =
      sigmaMultiply (charts (.inl i)).S (log i a) (log i b) (log i c))
    (sigma : ∀ i : I, SigmaPeriods (charts (.inl i)).S (Λ (.inl i)) (η (.inl i)))
    (exactness : ∀ i z, u i z = 0 ↔ ∃ a, Λ (.inl i) a = z)
    (mark : ∀ i, upperMarks i → A) (lift : ∀ i j, E →+ (D i).Point (mark i j))
    (w : ∀ i, upperMarks i → ℂ) :
    let q := fun (i : I) (j : upperMarks i) => (charts (.inl i)).q (.inl i) j
    let V := fun i => (D i).coordinates ι (u i) (charts (.inl i)).S (log i) (law i)
      (realize i) (sigma i) (exactness i)
    (∀ i j, ι (mark i j) = u i (q i j)) →
    (∀ i j, ι ((D i).model.π (mark i j) (lift i j Q)) = u i (z i / N)) →
    (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      ι ((D i).model.π (mark i j) (lift i j (basis.symm x).val)) = u i (Λ (.inl i) v / N)) →
    (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      (V i).value (mark i j) (lift i j (basis.symm x).val) (Λ (.inl i) v / N) (q i j) =
        Complex.exp (-(η (.inl i) v * w i j) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N))) →
    (∀ i j, q i j = N • w i j) →
    (∀ i j, (V i).value (mark i j) (lift i j Q) (z i / N) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j)) →
    ∀ x : Fin d → ZMod N,
    let y := curveModelDecode N P₀ Q hQ basis β₀ β (x ∘ f)
    let r := x (f .scalar)
    let Z := curveModelMarked N P₀ y.1
    let a := fun j => (y.2.1 j).val
    let b := fun j => (y.2.2 j).val
    let p := fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    let H := periodForms ((modeColumns I).trans f)
      (manyNodeSplitPeriods f Ω₀ Ω (twistLiftColumns z t) γ) (columnFlip ∘ f.symm)
    (∀ i j, tor r Z a b (.inl i) j = ((lift i j Z).value.toMul : F)) →
    ∀ i j, algebraMap F ℂ (tor r Z a b i j) * sigmaInverse (charts i).S (H.z i p) ((charts i).q i j) =
        Complex.exp (H.γ i j p - H.t i p * (charts i).q i j) := by
  intro q V hb hq period center hw init x y r Z a b p H ht i j
  cases i with
  | inr _ => exact Empty.elim j
  | inl i =>
    have hz : Z = orbitMarkedPoint Q basis (x ∘ f) :=
      curveModelMarked_coordinates P₀ Q hQ (columnSplit I N (x ∘ f)).1.1 (basis.symm (columnSplit I N (x ∘ f)).1.2)
    obtain ⟨ez,et⟩ := (chainDoublePeriodLog f Ω₀ Ω γ Λ η blocks z t x).2 (fun _ => 0) (fun _ => 0)
    rw [ht,hz]
    exact chainDoubleCenter f Ω₀ Ω (twistLiftColumns z t) γ (V i) Q basis i j (mark i j)
      (z i) (t i) (w i j) (q i j) (lift i j) (hb i j) (hq i j) (period i j) (center i j)
      (hw i j) (init i j) x (ez (.inl i)) (et (.inl i))
#print axioms chainDoubleTor
end
end Q484.JointCrystal
