import Q484.SignedFull.DirectPsiRawHeight
import Q484.SignedFull.DirectPsiManyGeneratorPoint
import Q484.HeightFull.ChosenWindowPsiLabels
import Q484.JointCrystal.ManyNodeFrameDoublePhysical
import Q484.JointCrystal.ManyNodeFrameDouble
import Q484.SingleCrystal.ChainNodeBounds

namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal
open Q484.Local Q484.HeightGrid Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => I ⊕ (Bool × Fin 2)
variable (W₀ W₁ : WeierstrassCurve.Affine K)
variable (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
variable (φ₀ : A₀ → WeierstrassCurve.Affine.Point (W₀.baseChange F))
variable (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
variable (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
variable (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels (upperMarks (I:=I)) i → F)


def rawWindowMoving (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁) (i : I) : Fin 3 → F :=
  ![gridAffineX W₁ (φ₁ (base z i)),gridAffineY W₁ (φ₁ (base z i)),vec r z a b (.inl i)]

def rawWindowTorus (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (j : PairIndex I) (s : Bool) : F :=
  let t := gridParameter W₁ (φ₁ (mark j.val.1 ⟨j.val.2,j.property⟩)) *
    tor r z a b (.inl j.val.1) ⟨j.val.2,j.property⟩
  if s then t else t⁻¹

theorem rawWindowRatio (c : I → F)
    (hc : ∀ i : I, ∀ (j : upperMarks i), gridAffineX W₁ (φ₁ (mark i j)) = (c j.val)⁻¹)
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (x : ChosenGenerator I (PairIndex I) → F) (hx : x (.inl ()) = (r.val:F)/N)
    (h₁ : ∀ l t, x (.inr (.inl (.inr (.inl l),t))) =
      ![vec r z a b (.inr (true,l)),gridAffineX W₁ (φ₁ (b l)),gridAffineY W₁ (φ₁ (b l))] t)
    (h₀ : ∀ l t, x (.inr (.inl (.inr (.inr l),t))) =
      ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ₀ (a l)),gridAffineY W₀ (φ₀ (a l))] t)
    {ok : Prop} (ho : ok) (g : PsiGenerator I (PairIndex I)) :
    ∃ k, Q484.Height.MarkedProjection.ratio (Q484.Height.MarkedProjection.point ok (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor r z a b)) k =
      rawPsiPoint x c (fun j => j.val.1) (fun j => j.val.2)
        (rawWindowMoving W₁ base φ₁ vec r z a b) (rawWindowTorus W₁ mark φ₁ tor r z a b) g := by
  let v := manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor r z a b
  obtain ⟨hX,hB,hW,hW',hi,hy,hy'⟩ := Q484.Height.MarkedProjection.generators v ((Q484.Height.MarkedProjection.valid ok v).mpr ho)
  rcases g with (_ | (⟨i | (l | l),t⟩ | ⟨j,s⟩)) | j
  · exact ⟨_,hX.trans hx.symm⟩
  · fin_cases t
    · exact ⟨_,hB (.inl i)⟩
    · exact ⟨_,hW (.inl i)⟩
    · exact ⟨_,hW' (.inl i)⟩
  · rw [rawPsiPoint,h₁]
    fin_cases t
    · exact ⟨_,hB (.inr (true,l))⟩
    · exact ⟨_,hW (.inr (true,l))⟩
    · exact ⟨_,hW' (.inr (true,l))⟩
  · rw [rawPsiPoint,h₀]
    fin_cases t
    · exact ⟨_,hB (.inr (false,l))⟩
    · exact ⟨_,hW (.inr (false,l))⟩
    · exact ⟨_,hW' (.inr (false,l))⟩
  · cases s
    · exact ⟨_,hy' (.inl j.val.1) ⟨j.val.2,j.property⟩⟩
    · exact ⟨_,hy (.inl j.val.1) ⟨j.val.2,j.property⟩⟩
  · refine ⟨_,(hi (.inl j.val.1) ⟨j.val.2,j.property⟩).trans ?_⟩
    change (v.W (.inl j.val.1) - gridAffineX W₁ (φ₁ (mark j.val.1 ⟨j.val.2,j.property⟩)))⁻¹ = _
    rw [hc]
    rfl

#print rawWindowMoving
#print rawWindowTorus
#print axioms rawWindowMoving
#print axioms rawWindowTorus
#print axioms rawWindowRatio
end
end Q484.Signed.Direct



