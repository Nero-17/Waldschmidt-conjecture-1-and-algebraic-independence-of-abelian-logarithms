import Mathlib

namespace Q484.U15FixedMarkedFraction
open MvPolynomial

variable {R : Type*} [CommRing R]
    (U : Bool × Bool → MvPolynomial Bool R) (t : Bool → R)

noncomputable def fraction (h : ∀ j, IsUnit (eval t (U (true, j)))) (j : Bool) : R :=
  eval t (U (false, j)) * ↑(h j).unit⁻¹

def Solves (J : Ideal R) (j : Bool) (y : R ⧸ J) : Prop :=
  y * eval₂ (Ideal.Quotient.mk J) (Ideal.Quotient.mk J ∘ t) (U (true, j)) =
    eval₂ (Ideal.Quotient.mk J) (Ideal.Quotient.mk J ∘ t) (U (false, j))

/-- Reduction keeps both coordinates of the fixed lift, even for the unit ideal. -/
theorem fixedMarkedFraction (h : ∀ j, IsUnit (eval t (U (true, j)))) :
    let f := fraction U t h
    (∀ j, f j * eval t (U (true, j)) = eval t (U (false, j))) ∧
    (∀ (J : Ideal R) j, (∃! y, Solves U t J j y) ∧
      ∀ y, Solves U t J j y ↔ y = Ideal.Quotient.mk J (f j)) ∧
    ∀ (J L : Ideal R) (hle : J ≤ L) j y, Solves U t J j y →
      Ideal.Quotient.factor hle y = Ideal.Quotient.mk L (f j) ∧
      Solves U t L j (Ideal.Quotient.factor hle y) := by
  intro f
  have orig (j : Bool) : f j * eval t (U (true, j)) = eval t (U (false, j)) := by
    dsimp only [f, fraction]
    rw [mul_assoc, (h j).val_inv_mul, mul_one]
  have iffSol (J : Ideal R) (j : Bool) (y : R ⧸ J) :
      Solves U t J j y ↔ y = Ideal.Quotient.mk J (f j) := by
    unfold Solves
    rw [← eval₂_comp, ← eval₂_comp]
    have eq := congrArg (Ideal.Quotient.mk J) (orig j)
    rw [map_mul] at eq
    rw [← eq]
    exact ((h j).map (Ideal.Quotient.mk J)).mul_left_inj
  refine ⟨orig, fun J j => ⟨?_, iffSol J j⟩, ?_⟩
  · exact ⟨_, (iffSol J j _).mpr rfl, fun y hy => (iffSol J j y).mp hy⟩
  · intro J L hle j y hy
    have e : Ideal.Quotient.factor hle y = Ideal.Quotient.mk L (f j) := by
      rw [(iffSol J j y).mp hy, Ideal.Quotient.factor_mk]
    exact ⟨e, (iffSol L j _).mpr e⟩

#print axioms fixedMarkedFraction
end Q484.U15FixedMarkedFraction
