import Q484.SingleCrystal.StreamVariableJointPrice
import Q484.SingleCrystal.StreamPureJointPrice
import Q484.JointCrystal.ManyDirectionPolynomial
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
noncomputable section
variable {V K S I J : Type} [Field K] [NumberField K] {d r : ℕ}

private theorem streamMonomial (u : V) (v : Fin r → V) (s : Finset (Fin r)) :
    ∃ m : V →₀ ℕ, (X u * ∏ i ∈ s, X (v i) : MvPolynomial V K) = monomial m 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Finsupp.single u 1, by rw [Finset.prod_empty,mul_one]; rfl⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm⟩ := ih
    rw [Finset.prod_insert hi,mul_left_comm,hm]
    refine ⟨Finsupp.single (v i) 1 + m,?_⟩
    change monomial (Finsupp.single (v i) 1) (1:K) * monomial m 1 = _
    rw [monomial_mul,one_mul]

private theorem streamTwoMass (σ : K →ₐ[ℚ] ℂ) (a : K) (ha : a = 0 ∨ a = 1) (m : V →₀ ℕ) :
    nodeMass σ 1 (C a - monomial m 1) ≤ 2 := by
  let P : MvPolynomial V K := C a - monomial m 1
  have hs : P.support ⊆ ({0,m} : Finset (V →₀ ℕ)) := by
    intro j hj
    by_contra h
    have hz : j ≠ 0 ∧ j ≠ m := by simpa using h
    apply (mem_support_iff.mp hj)
    simp [P,coeff_C,coeff_monomial,hz.1,hz.2,Ne.symm hz.1,Ne.symm hz.2]
  unfold nodeMass
  refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_
  · intro j _
    simp only [coeff_sub,coeff_C,coeff_monomial,Nat.cast_one,one_pow,Finset.prod_const_one,mul_one]
    rcases ha with rfl | rfl <;> split_ifs <;> simp
  · have hh : P.support.card ≤ 2 := (Finset.card_le_card hs).trans
      ((Finset.card_insert_le _ _).trans (by simp))
    change (∑ _j ∈ P.support, (1:ℝ)) ≤ 2
    simpa using (show (P.support.card:ℝ) ≤ 2 by exact_mod_cast hh)

def streamDirectionActual (h : Fin d ≃ Letter S) (lift : Option (Letter S) → MarkParam I J)
    (r : ℕ) (K : Type) [Field K] [NumberField K] : StreamDirectionData I J K (2*r) d where
  coeff := manyDirectionPolynomial h lift r K
  degree := 2*r+1
  denominator := 1
  mass := 2
  pos := by decide
  deg := by
    intro i
    refine (totalDegree_rename_le _ _).trans ?_
    unfold manyWordPolynomial
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X,add_comm]
    exact Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (by simp)) 1
  clear := by
    intro i
    have ha : pureCoordinates (2*r) (manyDirection S K) (h ∘ i) = 0 ∨
        pureCoordinates (2*r) (manyDirection S K) (h ∘ i) = 1 := streamPureZeroOne h i
    let t : MvPolynomial (MarkParam I J) (𝓞 K) :=
      X (lift none) * ∏ j, X (lift (some (h (i j))))
    rcases ha with ha | ha
    · exact ⟨0 - t, by simp [manyDirectionPolynomial,manyWordPolynomial,ha,t]⟩
    · exact ⟨1 - t, by simp [manyDirectionPolynomial,manyWordPolynomial,ha,t]⟩
  bound := by
    intro σ i
    obtain ⟨m,hm⟩ := streamMonomial (K:=K) (lift none) (fun j => lift (some (h (i j)))) Finset.univ
    simp only [manyDirectionPolynomial,manyWordPolynomial,map_sub,rename_C,map_mul,rename_X,map_prod,Function.comp_apply,hm]
    exact streamTwoMass σ _ (streamPureZeroOne h i) m

#print axioms streamDirectionActual
end
end Q484.CompareFull
