import Q484.HeightFull.ActualUUUHorizontal
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {D : Scheme.{0}} (O : A.variety.left.Opens) (f g : D ⟶ A.variety.left)
  {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
  (u : A.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point) (p : Spec (.of ℂ) ⟶ D)

def actualUUUTest : Prop :=
  ∃ P Q : A.pointsOver ℂ, p ≫ f = P.toMul.left ∧ p ≫ g = Q.toMul.left ∧
    P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧ Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧
    (P+Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧
    (P-Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O

def actualUUUSlope : ℂ :=
  if h : actualUUUTest (A:=A) O f g p then
    let P := h.choose
    let Q := h.choose_spec.choose
    (markedY (u P)/2-markedY (u Q)/2)/(markedX (u P)-markedX (u Q))
  else 0

theorem actualUUUSlope_on (ht : actualUUUTest (A:=A) O f g p)
    (P Q : A.pointsOver ℂ) (hp : p ≫ f = P.toMul.left) (hq : p ≫ g = Q.toMul.left) :
    actualUUUSlope (A:=A) O f g u p =
      (markedY (u P)/2-markedY (u Q)/2)/(markedX (u P)-markedX (u Q)) := by
  have eq {R S : A.pointsOver ℂ} (h : R.toMul.left = S.toMul.left) : R = S := by
    have e : R.toMul = S.toMul := Over.OverMorphism.ext h
    exact congrArg Additive.ofMul e
  have e₁ : ht.choose = P := eq (ht.choose_spec.choose_spec.1.symm.trans hp)
  have e₂ : ht.choose_spec.choose = Q := eq (ht.choose_spec.choose_spec.2.1.symm.trans hq)
  unfold actualUUUSlope
  rw [dif_pos ht]
  subst P
  subst Q
  rfl

theorem actualUUUSlope_off (ht : ¬ actualUUUTest (A:=A) O f g p) :
    actualUUUSlope (A:=A) O f g u p = 0 := dif_neg ht

#print axioms actualUUUSlope_on
#print axioms actualUUUSlope_off
end
end Q484.HeightFull

