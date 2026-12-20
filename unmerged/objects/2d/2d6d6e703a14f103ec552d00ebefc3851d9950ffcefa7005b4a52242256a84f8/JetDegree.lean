import Q484.CrystalFull.JetTransportPolynomial

namespace Q484.CrystalFull
open MvPolynomial
variable {I F : Type*} [Field F] [CharZero F]
    (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))

private def DegreePair (k : ℕ) (P : MvPolynomial I F) (d : ℕ) : Prop :=
  P.totalDegree ≤ d ∧ (D P).totalDegree ≤ d + k

private theorem degreePair_mul {k d e : ℕ} {P Q : MvPolynomial I F}
    (hp : DegreePair D k P d) (hq : DegreePair D k Q e) :
    DegreePair D k (P*Q) (d+e) := by
  constructor
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  apply (totalDegree_add _ _).trans
  exact max_le (((totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.2)).trans (by omega))
    (((totalDegree_mul _ _).trans (Nat.add_le_add hq.1 hp.2)).trans (by omega))

theorem horizontal_degree {k : ℕ} (h : ∀ i, (D (X i)).totalDegree ≤ 1+k)
    (P : MvPolynomial I F) : (D P).totalDegree ≤ P.totalDegree+k := by
  classical
  have one : DegreePair D k 1 0 := by simp [DegreePair]
  have hp (i : I) (n : ℕ) : DegreePair D k (X i ^ n) n := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ]
      exact degreePair_mul D ih ⟨(totalDegree_X _).le,h i⟩
  have prod (m : I →₀ ℕ) (s : Finset I) :
      DegreePair D k (∏ i ∈ s, X i ^ m i) (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact degreePair_mul D (hp _ _) ih
  have hid : eval₂Hom (C : F →+* MvPolynomial I F) X = RingHom.id _ := by
    apply ringHom_ext <;> intro i <;> simp
  conv_lhs => rw [← RingHom.id_apply P,← hid,P.as_sum]
  rw [map_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [eval₂Hom_monomial]
  have hc : DegreePair D k (C (P.coeff m)) 0 := by
    have hz : D (C (P.coeff m)) = 0 := D.map_algebraMap (P.coeff m)
    simp [DegreePair,hz]
  have hb := (degreePair_mul D hc (prod m m.support)).2
  rw [zero_add] at hb
  exact hb.trans (Nat.add_le_add_right (le_totalDegree hm) _)

theorem transportPolynomial_degree {k : ℕ} (h : ∀ i, (D (X i)).totalDegree ≤ 1+k)
    (P : MvPolynomial I F) (u : F) (H : ℕ) :
    (transportPolynomial D P u H).totalDegree ≤ P.totalDegree + H*k := by
  have step (n : ℕ) : (D^[n] P).totalDegree ≤ P.totalDegree + n*k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
      exact (horizontal_degree D h _).trans (Nat.add_le_add_right ih _)
  unfold transportPolynomial
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (step n).trans (Nat.add_le_add_left (Nat.mul_le_mul_right k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) _)

end Q484.CrystalFull
