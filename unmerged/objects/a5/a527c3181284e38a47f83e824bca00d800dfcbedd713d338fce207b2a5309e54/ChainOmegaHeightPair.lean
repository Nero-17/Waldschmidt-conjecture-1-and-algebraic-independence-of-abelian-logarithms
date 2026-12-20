import Q484.SingleCrystal.ChainAbsoluteHeightActual
import Q484.SingleCrystal.ChainOmegaHeight
import Q484.SingleCrystal.ChainAddSubHeight
import Q484.CrystalFull.JetModelInvariant
namespace Q484.HeightFull
open Q484.AddChange WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1800000
theorem chainOmegaHeightPair {K : Type} [Field K] [NumberField K] (Ω : Type)
    [Field Ω] [CharZero Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216) :
    ∃ h : Ω → ℝ, (∀ x, 0 ≤ h x) ∧
      (∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
        h (f x) = affineHeight (fun _ : Unit => x)) ∧
      ∀ i, ∃ (H : Point ((markedShort (g₂ i) (g₃ i)).baseChange Ω) → ℝ) (D : ℝ),
        (∀ a b, H (a+b) + H (a-b) = 2 * H a + 2 * H b) ∧
        ∀ a, |h (markedX a) - 2 * H a| ≤ D := by
  obtain ⟨h,hh,norm⟩ := chainAbsoluteHeight Ω
  refine ⟨h,hh,norm,?_⟩
  intro i
  let W := markedShort (g₂ i) (g₃ i)
  have hd : W.Δ = (M i).Δ := by
    have e := Q484.CrystalFull.jetModel_discriminant (M i)
    generalize (M i).Δ = t at e ⊢
    simp only [W,eq₂,eq₃,markedShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    linear_combination e / 1728
  letI : W.IsElliptic := by
    constructor
    rw [hd]
    exact (M i).isUnit_Δ
  exact chainOmegaHeightAux W h norm (chainAddSubHeight W)
#print axioms chainOmegaHeightPair
end Q484.HeightFull
