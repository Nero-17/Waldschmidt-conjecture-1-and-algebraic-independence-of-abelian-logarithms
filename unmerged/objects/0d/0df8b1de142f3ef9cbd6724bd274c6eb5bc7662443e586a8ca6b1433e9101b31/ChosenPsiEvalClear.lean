import Q484.HeightFull.ChosenPsiJetClear
import Q484.HeightFull.ChosenPsiIntegralRing
namespace Q484.Signed.Direct
open MvPolynomial
open scoped Classical
variable {R : Type} [CommRing R] {S : Subring R} {b d : ℕ}

theorem psiJetClear.finprod {I : Type} (s : Finset I) (x : I → PowerSeries R)
    (hx : ∀ i ∈ s, psiJetClear S b d (x i)) :
    psiJetClear S b d (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← map_one (PowerSeries.C : R →+* PowerSeries R)]
    exact psiJetClear.C (S.one_mem)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hx i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem psiJetClear.eval_scaled {I F : Type} [Field F]
    (φ : F →+* R) (x : I → PowerSeries R) (p : MvPolynomial I F) (z : F)
    (hc : ∀ m, φ (z * p.coeff m) ∈ S) (hx : ∀ i, psiJetClear S b d (x i)) :
    psiJetClear S b d (PowerSeries.C (φ z) * eval₂Hom (PowerSeries.C.comp φ) x p) := by
  conv => arg 4; rhs; rw [p.as_sum,map_sum]
  rw [Finset.mul_sum]
  refine psiJetClear.sum _ _ fun m _ => ?_
  rw [eval₂Hom_monomial, ← mul_assoc, RingHom.comp_apply, ← map_mul, ← map_mul]
  exact (psiJetClear.C (hc m)).mul (psiJetClear.finprod _ _ fun i _ => (hx i).pow (m i))

#print axioms psiJetClear.eval_scaled
end Q484.Signed.Direct
