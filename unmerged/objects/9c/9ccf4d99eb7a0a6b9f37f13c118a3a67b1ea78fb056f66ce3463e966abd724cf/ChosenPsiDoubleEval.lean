import Q484.HeightFull.ChosenPsiDoubleClear
import Q484.HeightFull.ChosenPsiIntegralRing
import Q484.HeightFull.ChosenPsiTorusClear
namespace Q484.Signed.Direct
open MvPolynomial
open scoped Classical
variable {R : Type} [CommRing R] {S : Subring R} {b d : ℕ}

theorem psiDoubleClear.finprod {I : Type} (s : Finset I) (x : I → PowerSeries R)
    (hx : ∀ i ∈ s, psiDoubleClear S b d (x i)) :
    psiDoubleClear S b d (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← map_one (PowerSeries.C : R →+* PowerSeries R)]
    exact psiDoubleClear.C (S.one_mem)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hx i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem psiDoubleClear.eval_scaled {I F : Type} [Field F]
    (φ : F →+* R) (x : I → PowerSeries R) (p : MvPolynomial I F) (z : F)
    (hc : ∀ m, φ (z * p.coeff m) ∈ S) (hx : ∀ i, psiDoubleClear S b d (x i)) :
    psiDoubleClear S b d (PowerSeries.C (φ z) * eval₂Hom (PowerSeries.C.comp φ) x p) := by
  conv => arg 4; rhs; rw [p.as_sum,map_sum]
  rw [Finset.mul_sum]
  refine psiDoubleClear.sum _ _ fun m _ => ?_
  rw [eval₂Hom_monomial, ← mul_assoc, RingHom.comp_apply, ← map_mul, ← map_mul]
  exact (psiDoubleClear.C (hc m)).mul (psiDoubleClear.finprod _ _ fun i _ => (hx i).pow (m i))

open Q484.HeightGrid Q484.Crystal
variable {I J F : Type} [Field F] [CharZero F]
theorem psiSubstitution_double {d : ℕ} (row col : J → I)
    (W : I → Fin 3 → PsiSeries I J F) (tor : J → Bool → PsiSeries I J F)
    (hw : ∀ i r, psiJetClear (psiChartRing I J F) b d (W i r))
    (ht : ∀ j s, psiDoubleClear (psiChartRing I J F) b d (tor j s))
    (g : PsiGenerator I J) :
    psiDoubleClear (psiChartRing I J F) b d (psiSubstitution row col W tor g) := by
  have init (a : ChosenGenerator I J) :
      psiDoubleClear (psiChartRing I J F) b d (psiInitial a) :=
    psiDoubleClear.C (psiCoeffRing_C (psiCoeffRing_X _ _))
  rcases g with ((u | (⟨i|i,r⟩ | ⟨j,s⟩)) | j)
  · exact init _
  · exact (hw i r).double
  · exact init _
  · exact (init _).mul (ht j s)
  · exact (psiInverse_clear _ (psiCoeffRing_X _ _) (hw (row j) 1)).double


#print axioms psiSubstitution_double
#print axioms psiDoubleClear.eval_scaled
end Q484.Signed.Direct
