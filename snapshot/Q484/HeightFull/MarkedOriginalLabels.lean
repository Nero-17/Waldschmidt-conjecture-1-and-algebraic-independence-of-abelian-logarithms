import Q484.HeightFull.MarkedOriginalOrder
namespace Q484.HeightFull
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection
open scoped Classical
variable {F I G : Type} [Field F] [CharZero F] [Fintype I] [LinearOrder I]
  [AddCommGroup G] {g₂ g₃ : F}

theorem markedOriginalLabels {H : Type*} [AddCommGroup H]
    (P : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ P)
    (φ : (markedShort g₂ g₃).Point →+ H) (inj : Function.Injective φ)
    (e : I → ℤ) (he : ∀ i, e i ≠ 0)
    (q : ∀ i, Labels (upperMarks (I:=I)) i → H)
    (eq : ∀ i (j : upperMarks i), q (.inl i) j = φ (e i • P j.val)) :
    ∀ i, LinearIndependent ℤ (q i) := by
  have sub : LinearIndependent ℤ (fun i => φ (P i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    apply Fintype.linearIndependent_iff.mp ind a _ i
    apply inj
    rw [map_sum,map_zero]
    simpa only [map_zsmul] using ha
  rintro (i|i)
  · exact markedOriginalFree _ sub e he (fun i => q (.inl i))
      (fun i j => (eq i j).trans (map_zsmul _ _ _)) i
  · letI : IsEmpty (Labels (upperMarks (I:=I)) (.inr i)) := inferInstanceAs (IsEmpty Empty)
    exact linearIndependent_empty_type

theorem markedOriginalInputs [Nonempty I] (P : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ P)
    (φ : G →+ (markedShort g₂ g₃).Point)
    (Q : ∀ i, upperMarks i → G) (eq : ∀ i j, φ (Q i j) = P j.val) :
    (∀ i j, (2:ℕ) • Q i j ≠ 0) ∧
    (∃ originPt : (markedShort g₂ g₃).Point, addOrderOf originPt = 0) ∧
    (∀ i j, markedY (φ (Q i j)) ≠ 0) :=
  markedOriginalOrder P ind (fun _ => 1) (fun _ => one_ne_zero) φ Q
    (fun i j => (eq i j).trans (one_smul ℤ _).symm)
#print axioms markedOriginalLabels
#print axioms markedOriginalInputs
end Q484.HeightFull
