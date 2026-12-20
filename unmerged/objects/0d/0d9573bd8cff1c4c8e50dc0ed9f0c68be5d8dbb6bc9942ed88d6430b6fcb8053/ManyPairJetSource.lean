import Q484.SignedFull.DirectPsiChartBound
import Q484.JointCrystal.ManyPairGrid
import Q484.CrystalFull.JetHeightManyExtension
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Smooth MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000
variable {ι F : Type} [Field F]
local notation "Vars" => (Unit × P (fun _ : Option ι × Fin 2 => Empty))
local notation "Axis" => ((Option ι × Fin 2) × Fin 3)

def manyPairJetSourceVar : Vars → MvPolynomial Axis F
  | (_,none) => 1
  | (_,some (.inl _)) => 0
  | (_,some (.inr (.inl (i,r)))) => X (i, ![(2 : Fin 3),0,1] r)
  | (_,some (.inr (.inr (⟨_,j⟩,_)))) => Empty.elim j

def manyPairJetSource (p : MvPolynomial Vars F) : MvPolynomial Axis F := aeval (manyPairJetSourceVar (F:=F)) p

theorem manyPairJetSource_degree (p : MvPolynomial Vars F) :
    (manyPairJetSource p).totalDegree ≤ p.totalDegree := by
  classical
  let Z : Vars → MvPolynomial Axis F := manyPairJetSourceVar
  have hv (i) : (Z i).totalDegree ≤ 1 := by
    rcases i with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
    · simp [Z,manyPairJetSourceVar]
    · simp [Z,manyPairJetSourceVar]
    · simp [Z,manyPairJetSourceVar]
    · exact Empty.elim j
  change (aeval Z p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [p.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (p.coeff d) : MvPolynomial Axis F).totalDegree +
    (∏ i ∈ d.support, Z i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (show (∑ i ∈ d.support, d i) ≤ p.totalDegree from le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

theorem manyPairJetSource_integral [CharZero F] (a : F) (p : MvPolynomial Vars F)
    (A : Subring F) (hp : C a * p ∈ jetIntegral _ A) :
    C a * manyPairJetSource p ∈ jetIntegral _ A := by
  let Z : Vars → MvPolynomial Axis F := manyPairJetSourceVar
  have hz (i) : C (1:F) * Z i ∈ jetIntegral _ A := by
    rw [map_one,one_mul]
    rcases i with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
    · exact (jetIntegral _ A).one_mem
    · exact (jetIntegral _ A).zero_mem
    · exact jetIntegral_X A _
    · exact Empty.elim j
  have hc := jetIntegral_aeval A 1 A.one_mem Z hz _ hp _ le_rfl
  simp only [one_pow,map_one,one_mul,map_mul,aeval_C] at hc
  exact hc

theorem manyPairJetSource_mass (ψ : F →+* ℂ) (p : MvPolynomial Vars F) :
    simplexMass (MvPolynomial.map ψ (manyPairJetSource p)) ≤ simplexMass (MvPolynomial.map ψ p) := by
  classical
  let Z : Vars → MvPolynomial Axis F := manyPairJetSourceVar
  have hz (i) : simplexMass (MvPolynomial.map ψ (Z i)) ≤ 1 := by
    rcases i with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
    · simpa [Z,manyPairJetSourceVar] using (simplexMass_one (ι := Axis))
    · simp [Z,manyPairJetSourceVar,simplexMass]
    · rw [show Z ((),some (.inr (.inl (i,r)))) = X (i, ![(2 : Fin 3),0,1] r) from rfl,map_X]
      exact simplexMass_X _
    · exact Empty.elim j
  unfold manyPairJetSource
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

#print axioms manyPairJetSource_degree
#print axioms manyPairJetSource_integral
#print axioms manyPairJetSource_mass
end
end Q484.JointCrystal

