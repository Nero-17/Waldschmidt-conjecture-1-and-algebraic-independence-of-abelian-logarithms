import Q484.HeightGrid.Shear
import Q484.HeightFull.ChosenGeneratorField
import Q484.HeightFull.HJetDerivation

namespace Q484.Signed.Direct
open Q484.HeightGrid MvPolynomial
noncomputable section
variable {I J F : Type} [Field F]

def directPsiAxis (i : I) (r : Fin 3) : ChosenGenerator I J := .inr (.inl (.inl i,r))

def directPsiDz (g₂ : F) (i : I) :
    Derivation F (MvPolynomial (ChosenGenerator I J) F) (MvPolynomial (ChosenGenerator I J) F) :=
  (X (directPsiAxis i 1) : MvPolynomial (ChosenGenerator I J) F) • pderiv (directPsiAxis i 0) +
  (X (directPsiAxis i 2) : MvPolynomial (ChosenGenerator I J) F) • pderiv (directPsiAxis i 1) +
  (6 * (X (directPsiAxis i 1) * X (directPsiAxis i 1)) - C (g₂/2) :
    MvPolynomial (ChosenGenerator I J) F) • pderiv (directPsiAxis i 2)

def directPsiDeriv (g₂ : F) (i : I) (r : Fin 3) (h : ℕ) :
    MvPolynomial (ChosenGenerator I J) F :=
  (directPsiDz g₂ i)^[h] (X (directPsiAxis i r))

theorem directPsiDeriv_hjet {K : Type} [NormedField K] [Algebra F K]
    (a : ChosenGenerator I J → K) (g₂ : F) (i : I) :
    HJet (fun h => aeval a (directPsiDeriv g₂ i 1 h))
      (fun h => aeval a (directPsiDeriv g₂ i 2 h))
      (fun h => aeval a (directPsiDeriv g₂ i 0 h)) (algebraMap F K g₂) := by
  classical
  refine derivation_hjet (directPsiDz g₂ i) (aeval a) (X (directPsiAxis i 1))
    (X (directPsiAxis i 2)) (X (directPsiAxis i 0)) g₂ ?_ ?_ ?_
  all_goals simp [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul]

def directPsiShift (n₀ : ℕ) (g₂ : F) (i : I) (r : Fin 3) :
    PowerSeries (MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F)) :=
  PowerSeries.mk fun h =>
    C (C ((h.factorial : F)⁻¹) * directPsiDeriv g₂ i r h *
      (C (n₀:F) * X (.inl ())) ^ h) * X (.inl (.inl (i,0))) ^ h +
    if h = 1 ∧ r = 0 then C (C (n₀:F) * X (.inl ())) * X (.inl (.inl (i,1))) else 0

private theorem shift_hom {V R : Type} [CommRing R] (a b : R) (z t : V) (r : Fin 3) (h : ℕ) :
    (C a * X z ^ h + if h = 1 ∧ r = 0 then C b * X t else 0).IsHomogeneous h := by
  apply IsHomogeneous.add
  · simpa only [zero_add] using (isHomogeneous_C V a).mul (isHomogeneous_X_pow z h)
  · split
    · next he => rw [he.1]; exact isHomogeneous_C_mul_X _ _
    · intro d hd
      exact (hd (by simp)).elim

theorem directPsiShift_homogeneous (n₀ : ℕ) (g₂ : F) (i : I) (r : Fin 3) (h : ℕ) :
    (PowerSeries.coeff h (directPsiShift (J:=J) n₀ g₂ i r)).IsHomogeneous h := by
  rw [directPsiShift,PowerSeries.coeff_mk]
  exact shift_hom _ _ _ _ r h

#print axioms directPsiDeriv_hjet
#print axioms directPsiShift_homogeneous
end
end Q484.Signed.Direct
