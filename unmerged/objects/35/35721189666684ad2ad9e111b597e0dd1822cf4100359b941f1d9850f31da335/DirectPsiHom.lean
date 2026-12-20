import Q484.HeightFull.ChosenPsiJet
namespace Q484.Signed.Direct
variable {V R : Type} [CommRing R]
open MvPolynomial
theorem psiHom_add {P Q : PowerSeries (MvPolynomial V R)}
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (hq : ∀ h, (PowerSeries.coeff h Q).IsHomogeneous h) :
    ∀ h, (PowerSeries.coeff h (P + Q)).IsHomogeneous h := by
  intro h
  rw [map_add]
  exact (hp h).add (hq h)
theorem psiHom_mul {P Q : PowerSeries (MvPolynomial V R)}
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (hq : ∀ h, (PowerSeries.coeff h Q).IsHomogeneous h) :
    ∀ h, (PowerSeries.coeff h (P * Q)).IsHomogeneous h := by
  intro h
  rw [PowerSeries.coeff_mul]
  apply MvPolynomial.IsHomogeneous.sum
  intro p hmem
  have he : p.1 + p.2 = h := by simpa using hmem
  simpa only [he] using (hp p.1).mul (hq p.2)
theorem psiHom_const (a : R) :
    ∀ h, (PowerSeries.coeff h (PowerSeries.C (C a : MvPolynomial V R))).IsHomogeneous h := by
  intro h
  rw [PowerSeries.coeff_C]
  split
  · subst h
    exact isHomogeneous_C _ _
  · exact isHomogeneous_zero _ _ _
theorem psiHom_pow {P : PowerSeries (MvPolynomial V R)}
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h) (n : ℕ) :
    ∀ h, (PowerSeries.coeff h (P^n)).IsHomogeneous h := by
  induction n with
  | zero => simpa using (psiHom_const (V:=V) (1:R))
  | succ n ih => rw [pow_succ]; exact psiHom_mul ih hp
theorem psiHom_eval {F A : Type} [CommRing F] (φ : F →+* R) (z : A → PowerSeries (MvPolynomial V R))
    (hz : ∀ a h, (PowerSeries.coeff h (z a)).IsHomogeneous h) (q : MvPolynomial A F) :
    ∀ h, (PowerSeries.coeff h (MvPolynomial.eval₂Hom ((PowerSeries.C.comp MvPolynomial.C).comp φ) z q)).IsHomogeneous h := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact psiHom_const (φ a)
  | add p q hp hq => rw [map_add]; exact psiHom_add hp hq
  | mul_X p i hp => rw [map_mul]; apply psiHom_mul hp; simpa using hz i
#print axioms psiHom_eval
end Q484.Signed.Direct

