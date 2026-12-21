import Q484.MixedSlots.ThreeGridManyRateN6
import Q484.MixedSlots.ThreeGridExpansion
namespace Q484.MixedSlots
open MvPolynomial Q484.Readout Q484.PositiveSection Q484.ChartPhysical Q484.Smooth Q484.Local
open scoped Classical
set_option maxHeartbeats 1600000
noncomputable section
variable {V I F : Type} [Field F]

private theorem packProdDegree {P Q : MvPolynomial V (MvPolynomial I F)} {d e : ℕ}
    (hp : ∀ m, (P.coeff m).totalDegree ≤ d)
    (hq : ∀ m, (Q.coeff m).totalDegree ≤ e) (m : V →₀ ℕ) :
    ((P*Q).coeff m).totalDegree ≤ d+e := by
  rw [coeff_mul]
  apply totalDegree_finsetSum_le
  intro p _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem threeGridZeroPackDegreeN7 (p : MvPolynomial (V ⊕ I) F) (m : V →₀ ℕ) :
    ((threeGridPack p).coeff m).totalDegree ≤ p.totalDegree := by
  let f : V ⊕ I → MvPolynomial V (MvPolynomial I F) :=
    Sum.elim X (fun i => C (X i))
  have gen (i : V ⊕ I) (u : V →₀ ℕ) : ((f i).coeff u).totalDegree ≤ 1 := by
    cases i with
    | inl v =>
      change ((X v : MvPolynomial V (MvPolynomial I F)).coeff u).totalDegree ≤ 1
      rw [coeff_X]
      split <;> simp
    | inr j =>
      change ((C (X j) : MvPolynomial V (MvPolynomial I F)).coeff u).totalDegree ≤ 1
      rw [coeff_C]
      split <;> simp
  have unit (u : V →₀ ℕ) : ((1 : MvPolynomial V (MvPolynomial I F)).coeff u).totalDegree ≤ 0 := by
    rw [coeff_one]
    split <;> simp
  have powers (i : V ⊕ I) (n : ℕ) : ∀ u, ((f i ^ n).coeff u).totalDegree ≤ n := by
    induction n with
    | zero => rw [pow_zero]; exact unit
    | succ n ih => rw [pow_succ]; exact packProdDegree ih (gen i)
  have prod (a : V ⊕ I →₀ ℕ) (s : Finset (V ⊕ I)) :
      ∀ u, ((∏ i ∈ s, f i ^ a i).coeff u).totalDegree ≤ ∑ i ∈ s, a i := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact unit
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact packProdDegree (powers i _) ih
  conv_lhs => rw [p.as_sum,map_sum,coeff_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  change ((eval₂Hom (C.comp C) f (monomial a (p.coeff a))).coeff m).totalDegree ≤ _
  rw [eval₂Hom_monomial]
  have const (u : V →₀ ℕ) :
      ((C (C (p.coeff a)) : MvPolynomial V (MvPolynomial I F)).coeff u).totalDegree ≤ 0 := by
    rw [coeff_C]
    split <;> simp
  exact (packProdDegree const (prod a a.support) m).trans (by rw [zero_add]; exact le_totalDegree ha)

variable [Fintype V] [Fintype I] {d : ℕ}
theorem threeGridZeroTaylorDegreeN7
    (W : Fin d → I → MvPolynomial (V ⊕ I) F) (p : MvPolynomial (V ⊕ I) F)
    (D : ℕ) (hD : ∀ i j, (W i j).totalDegree ≤ D)
    (a : Fin d → ℕ) (m : V →₀ ℕ) :
    ((threeGridTaylor W p a).coeff m).totalDegree ≤ p.totalDegree + (∑ i, a i)*D := by
  have step (i : Fin d) (j : V ⊕ I) : (threeGridField W i j).totalDegree ≤ D := by
    cases j with
    | inl v => simp [threeGridField]
    | inr l => exact hD i l
  have word (k : ℕ) (u : Fin k → Fin d) :
      (wordDeriv (fun i => zeroWordD (threeGridField W) i) u p).totalDegree ≤ p.totalDegree + k*D := by
    induction k with
    | zero => simp [wordDeriv]
    | succ k ih =>
      have h := ih (Fin.init u)
      rw [← Fin.snoc_init_self u,wordDeriv_snoc,zeroWordD_apply]
      apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (step _ j)
        ((flowDegree_partial _ _).trans h)).trans ?_)
      rw [Nat.succ_mul]
      omega
  unfold threeGridTaylor
  refine (threeGridZeroPackDegreeN7 _ _).trans ?_
  unfold nodeDerivativePolynomial wordCoefficient
  apply totalDegree_finsetSum_le
  intro u _
  split
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact word _ u
  · simp

theorem threeGridZeroManyDegreeN7
    (r s : I → Fin d → MvPolynomial V F) (g : I → F)
    (p : MvPolynomial (V ⊕ (I × Fin 3)) F) (R : ℕ)
    (hr : ∀ i l, (r i l).totalDegree ≤ R) (hs : ∀ i l, (s i l).totalDegree ≤ R)
    (a : Fin d → ℕ) (m : V →₀ ℕ) :
    ((threeGridTaylor (threeGridManyFieldN6 r s g) p a).coeff m).totalDegree ≤
      p.totalDegree + (∑ i, a i)*(2+R) := by
  apply threeGridZeroTaylorDegreeN7
  rintro l ⟨i,j⟩
  have h : (rename (Sum.inl : V → V ⊕ (I × Fin 3)) (r i l)).totalDegree ≤ R :=
    (totalDegree_rename_le _ _).trans (hr i l)
  have k : (rename (Sum.inl : V → V ⊕ (I × Fin 3)) (s i l)).totalDegree ≤ R :=
    (totalDegree_rename_le _ _).trans (hs i l)
  fin_cases j
  · change (rename Sum.inl (s i l) + X (Sum.inr (i,(1 : Fin 3))) * rename Sum.inl (r i l)).totalDegree ≤ _
    apply (totalDegree_add _ _).trans
    refine max_le (k.trans (by omega)) ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X]
    omega
  · change (X (Sum.inr (i,(2 : Fin 3))) * rename Sum.inl (r i l)).totalDegree ≤ _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    omega
  · change ((6 * X (Sum.inr (i,(1 : Fin 3))) ^ 2 - C (g i)) * rename Sum.inl (r i l)).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ h)
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [show (6 : MvPolynomial (V ⊕ (I × Fin 3)) F) = C (6 : F) by rw [map_ofNat],
        totalDegree_C,zero_add,totalDegree_X_pow]
    · simp

#print axioms threeGridZeroManyDegreeN7
#print axioms threeGridZeroTaylorDegreeN7
end
end Q484.MixedSlots
