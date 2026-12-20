import Q484.SignedFull.DirectPsiChart
import Q484.SignedFull.DirectTransportIntegral
import Q484.CrystalFull.JetHeightCentral
import Q484.Tensor.Joint

namespace Q484.Signed.Direct
open Q484.Height.MarkedProjection Q484.HeightGrid Q484.CrystalFull Q484.Smooth
open MvPolynomial NumberField
variable {I J : Type} {K : PsiAxis I → Type} (e : Sigma K ≃ J) {F : Type} [Field F]
set_option maxHeartbeats 1600000

theorem psiChartPoly_degree (p : MvPolynomial (Unit × P K) F) :
    (psiChartPoly e p).totalDegree ≤ p.totalDegree := by
  classical
  let Z : Unit × P K → MvPolynomial (PsiGenerator I J) F :=
    fun i => (psiChartVar e i).elim 1 X
  have hv (i) : (Z i).totalDegree ≤ 1 := by
    unfold Z
    cases psiChartVar e i <;> simp
  change (aeval Z p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [p.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (p.coeff d) : MvPolynomial (PsiGenerator I J) F).totalDegree +
    (∏ i ∈ d.support, Z i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (show (∑ i ∈ d.support, d i) ≤ p.totalDegree from le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

theorem psiChartPoly_clear [NumberField F] {D : Ideal (𝓞 F)}
    {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p) :
    gridIdealClear D (psiChartPoly e p) := by
  refine integral_substitution (fun i => (psiChartVar e i).elim 1 X) ?_ hp
  intro i
  cases psiChartVar e i with
  | none => exact gridIdealClear.one _
  | some j =>
    intro m a _
    refine ⟨a * (X j : MvPolynomial (PsiGenerator I J) (𝓞 F)).coeff m, ?_⟩
    rw [map_mul, ← coeff_map, map_X]
    rfl

theorem psiChartPoly_integral [CharZero F] (b : F) (p : MvPolynomial (Unit × P K) F)
    (hp : ∀ m, IsIntegral ℤ (b * p.coeff m)) :
    ∀ m, IsIntegral ℤ (b * (psiChartPoly e p).coeff m) := by
  let A := (integralClosure ℤ F).toSubring
  let Z : Unit × P K → MvPolynomial (PsiGenerator I J) F :=
    fun i => (psiChartVar e i).elim 1 X
  have hz (i) : C (1:F) * Z i ∈ jetIntegral _ A := by
    rw [map_one, one_mul]
    unfold Z
    cases psiChartVar e i with
    | none => exact (jetIntegral _ A).one_mem
    | some j => exact jetIntegral_X A j
  have h : C b * p ∈ jetIntegral _ A := by
    intro m
    rw [coeff_C_mul]
    exact hp m
  have hc := jetIntegral_aeval A 1 A.one_mem Z hz _ h _ le_rfl
  simp only [one_pow,map_one,one_mul,map_mul,aeval_C] at hc
  intro m
  have hm : (C b * psiChartPoly e p).coeff m ∈ A := hc m
  rw [coeff_C_mul] at hm
  exact hm

theorem psiChartPoly_mass (ψ : F →+* ℂ) (p : MvPolynomial (Unit × P K) F) :
    simplexMass (MvPolynomial.map ψ (psiChartPoly e p)) ≤ simplexMass (MvPolynomial.map ψ p) := by
  classical
  let Z : Unit × P K → MvPolynomial (PsiGenerator I J) F :=
    fun i => (psiChartVar e i).elim 1 X
  have hz (i) : simplexMass (MvPolynomial.map ψ (Z i)) ≤ 1 := by
    unfold Z
    cases psiChartVar e i with
    | none => simpa using (simplexMass_one (ι := PsiGenerator I J))
    | some j => simpa using simplexMass_X j
  unfold psiChartPoly
  conv_lhs => rw [p.as_sum,map_sum,map_sum]
  conv_rhs => unfold simplexMass; rw [support_map_of_injective p ψ.injective]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [aeval_monomial,coeff_map]
  change simplexMass (MvPolynomial.map ψ
    (C (p.coeff m) * ∏ i ∈ m.support, Z i ^ m i)) ≤ _
  rw [map_mul,map_C,map_prod]
  refine (simplexMass_mul _ _).trans (mul_le_of_le_one_right (simplexMass_nonneg _) ?_ |>.trans
    (simplexMass_C _))
  refine (simplexMass_prod _ _).trans (Finset.prod_le_one₀ (fun _ _ => simplexMass_nonneg _) ?_)
  intro i _
  rw [map_pow]
  exact (simplexMass_pow _ _).trans (pow_le_one₀ (simplexMass_nonneg _) (hz i))

theorem psiChartPoly_price [Fintype I] [∀ i, Fintype (K i)] (ψ : F →+* ℂ)
    (p : MvPolynomial (Unit × P K) F) {d : ℕ} {G : ℝ} (hd : p.totalDegree ≤ d)
    (hp : ∀ m, ‖ψ (p.coeff m)‖ ≤ Real.exp G) :
    simplexMass (MvPolynomial.map ψ (psiChartPoly e p)) ≤
      ((d:ℝ)+1)^Fintype.card (Unit × P K) * Real.exp G := by
  classical
  refine (psiChartPoly_mass e ψ p).trans ?_
  simp only [simplexMass,support_map_of_injective p ψ.injective,coeff_map]
  refine (Finset.sum_le_sum fun m _ => hp m).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Q484.Tensor.joint_support_card p hd)
    (Real.exp_pos _).le

#print axioms psiChartPoly_degree
#print axioms psiChartPoly_clear
#print axioms psiChartPoly_integral
#print axioms psiChartPoly_price
end Q484.Signed.Direct



