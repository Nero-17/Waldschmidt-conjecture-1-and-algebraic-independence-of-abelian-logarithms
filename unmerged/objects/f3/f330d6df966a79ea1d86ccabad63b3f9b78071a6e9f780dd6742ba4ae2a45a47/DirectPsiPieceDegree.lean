import Q484.SignedFull.DirectPsiCutEval
import Q484.SignedFull.DirectPsiSplitDegree
import Q484.HeightFull.ChosenIdealWord

namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.Crystal Q484.HeightGrid NumberField MvPolynomial
variable {I J F : Type} [Field F] [Fintype I] [Fintype J] {h : ℕ}
    (c : I → F) (idx : Fin h → MarkParam I J)
    (q : MvPolynomial (ChosenGenerator I J) F) (m : ChosenGenerator I J →₀ ℕ)

theorem directPsiPiece_degree_add (hm : m ∈ q.support) :
    (directPsiPiece c idx q m).totalDegree + (psiFixedPoly F m).totalDegree ≤ h + q.totalDegree := by
  unfold directPsiPiece
  have hf := (totalDegree_rename_le (Sum.inl (β := PsiMoving I J)) _).trans (directPsiFactor_degree c idx)
  have hg := totalDegree_rename_le (Sum.inr (α := MarkIndex I J)) (psiMovingPoly q m)
  refine (Nat.add_le_add_right ((totalDegree_mul _ _).trans (Nat.add_le_add hf hg)) _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (psiSplit_degree q m hm) _

theorem directPsiPiece_degree (hm : m ∈ q.support) :
    (directPsiPiece c idx q m).totalDegree ≤ h + q.totalDegree :=
  (Nat.le_add_right _ _).trans (directPsiPiece_degree_add c idx q m hm)

private theorem psiRenameIntegral {U V : Type} (f : U → V) (hf : Function.Injective f)
    {p : MvPolynomial U F} {A : Subring F} (hp : p ∈ jetIntegral _ A) :
    rename f p ∈ jetIntegral _ A := by
  intro d
  by_cases hd : (rename f p).coeff d = 0
  · rw [hd]; exact A.zero_mem
  obtain ⟨b,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [coeff_rename_mapDomain _ hf]
  exact hp b

theorem directPsiFactor_integral {b : ℕ} (hc : ∀ i, (b:F) * c i ∈ (integralClosure ℤ F).toSubring) :
    C ((b^h : ℕ) : F) * directPsiFactor c idx ∈ jetIntegral _ (integralClosure ℤ F).toSubring := by
  let A := (integralClosure ℤ F).toSubring
  have hh : (∏ _j : Fin h, (C (b:F) : MvPolynomial (MarkIndex I J) F)) = C ((b^h : ℕ) : F) := by simp
  rw [← hh,directPsiFactor,← Finset.prod_mul_distrib]
  refine (jetIntegral _ A).prod_mem fun j _ => ?_
  cases idx j with
  | inl t => exact (jetIntegral _ A).mul_mem (jetIntegral_C A (jet_nat_mem A b)) (jetIntegral_X A t)
  | inr i =>
    change C (b:F) * C (c i) ∈ jetIntegral _ A
    rw [← map_mul]
    exact jetIntegral_C A (hc i)

theorem directPsiPiece_integral {b d : ℕ} (hc : ∀ i, (d:F) * c i ∈ (integralClosure ℤ F).toSubring)
    (hq : C (b:F) * q ∈ jetIntegral _ (integralClosure ℤ F).toSubring) :
    C ((b*d^h : ℕ) : F) * directPsiPiece c idx q m ∈ jetIntegral _ (integralClosure ℤ F).toSubring := by
  have hf := psiRenameIntegral (Sum.inl (β := PsiMoving I J)) Sum.inl_injective (directPsiFactor_integral c idx hc)
  have hg := psiRenameIntegral (Sum.inr (α := MarkIndex I J)) Sum.inr_injective (psiMovingPoly_integral hq m)
  rw [map_mul,rename_C] at hf hg
  rw [directPsiPiece,Nat.cast_mul,map_mul,mul_comm (C (b:F)),mul_mul_mul_comm]
  exact (jetIntegral _ _).mul_mem hf hg

#print axioms directPsiPiece_degree
#print axioms directPsiPiece_integral
end Q484.Signed.Direct
