import Q484.SingleCrystal.ChainOriginRead
import Q484.HeightFull.MarkedOrdinateNonzero
import Q484.HeightFull.MarkedUnitMapPoint
namespace Q484.HeightFull
open Q484.Height.ComplexFactor
variable {I K H : Type} [LinearOrder I] [Fintype I] [Field K] [CharZero K]
    [AddCommGroup H] {g₂ g₃ : K} [(markedShort g₂ g₃).IsElliptic]

theorem chainNodeMarkRead (q : ∀ i : I, upperMarks i → (markedShort g₂ g₃).Point)
    (read : (markedShort g₂ g₃).Point →+ H) (P : I → H) (ind : LinearIndependent ℤ P)
    (e : I → ℤ) (he : ∀ i, e i ≠ 0)
    (eq : ∀ i k, read (q i k) = e i • P k.val) :
    (Nonempty I → ∃ pt : (markedShort g₂ g₃).Point, addOrderOf pt = 0) ∧
    (∀ i k, q i k ≠ 0) ∧ (∀ i k, markedY (q i k) ≠ 0) := by
  refine ⟨chainOriginRead q read P ind e he (fun i => eq i ⟨i,le_rfl⟩),?_,?_⟩
  · intro i k hz
    apply markedIndependentZsmul ind k.val _ (he i)
    rw [← eq i k,hz,map_zero]
  · intro i k
    apply (markedOrdinateNonzero _).mp
    intro hz
    have hd := congrArg read hz
    rw [map_nsmul,map_zero,eq,← addOrderOf_dvd_iff_nsmul_eq_zero,
      markedIndependentOrder ind k.val _ (he i)] at hd
    norm_num at hd

theorem chainNodeMarkTwo {F A B : Type} [Field F] [AddCommGroup A] [AddCommGroup B]
    (q : ∀ i : I, upperMarks i → (markedShort g₂ g₃).Point)
    (hord : ∀ i k, markedY (q i k) ≠ 0)
    (inc : K →+* F) [(markedShort (inc g₂) (inc g₃)).IsElliptic] (mark : ∀ i : I, upperMarks i → A)
    (φ : A →+ (markedShort (inc g₂) (inc g₃)).Point)
    (hmark : ∀ i k, φ (mark i k) = markedMapPoint inc g₂ g₃ (q i k))
    (φ₁ : A →+ B) (inj₁ : Function.Injective φ₁) :
    ∀ i k, (2:ℕ) • φ₁ (mark i k) ≠ 0 := by
  intro i k hz
  rw [← map_nsmul,map_eq_zero_iff _ inj₁] at hz
  have hd := congrArg φ hz
  rw [map_nsmul,hmark,map_zero,← map_nsmul,map_eq_zero_iff _ (markedMapPoint_injective _ _ _)] at hd
  exact (markedOrdinateNonzero _).mpr (hord i k) hd

#print axioms chainNodeMarkRead
#print axioms chainNodeMarkTwo
end Q484.HeightFull
