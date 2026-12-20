import Q484.JointCrystal.Entry75JinReceive
import Q484.JointCrystal.Receiving
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
noncomputable section
set_option maxHeartbeats 3000000
variable {V K I J ι κ : Type} [Field K] [NumberField K] {d r N : ℕ}

private theorem jinMonomial (u : V) (v : Fin r → V) (s : Finset (Fin r)) :
    ∃ m : V →₀ ℕ, (X u * ∏ i ∈ s, X (v i) : MvPolynomial V K) = monomial m 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Finsupp.single u 1, by rw [Finset.prod_empty,mul_one]; rfl⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm⟩ := ih
    rw [Finset.prod_insert hi,mul_left_comm,hm]
    refine ⟨Finsupp.single (v i) 1 + m,?_⟩
    change monomial (Finsupp.single (v i) 1) (1:K) * monomial m 1 = _
    rw [monomial_mul,one_mul]

private theorem jinTwoMass (σ : K →ₐ[ℚ] ℂ) (a : K) (ha : a = 0 ∨ a = 1) (m : V →₀ ℕ) :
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


variable (ix : Fin d ≃ Col ι κ) (lift : Option (Col ι κ) → MarkParam I J)

def jinDirectionData (r : ℕ) (F : Type) [Field F] [NumberField F] :
    StreamDirectionData I J F r d where
  coeff := fun i => C (pureCoordinates r (jetDirection ι κ F ∘ ix) i) -
    X (lift none) * ∏ j, X (lift (some (ix (i j))))
  degree := r+1
  denominator := 1
  mass := 2
  pos := by decide
  deg := by
    intro i
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X,add_comm]
    exact Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (by simp)) 1
  clear := by
    intro i
    let t : MvPolynomial (MarkParam I J) (𝓞 F) :=
      X (lift none) * ∏ j, X (lift (some (ix (i j))))
    rcases jinPureZeroOne (K:=F) ix i with ha | ha
    · exact ⟨0 - t, by simp [ha,t]⟩
    · exact ⟨1 - t, by simp [ha,t]⟩
  bound := by
    intro σ i
    obtain ⟨m,hm⟩ := jinMonomial (K:=F) (lift none) (fun j => lift (some (ix (i j)))) Finset.univ
    rw [hm]
    exact jinTwoMass σ _ (jinPureZeroOne ix i) m

variable {A : Type} [Field A] [CharZero A] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → A) (B : Matrix (Fin 2) (Fin 2) A)
    (c c₀ : Cross ι κ A) (a : Node ι κ N)

def jinDirectionPoint : Option (Col ι κ) → A :=
  let H := fiveShears (fun j => ((a (.inr j)).val : A))
  let n := fun i => ((a (.inl i)).val : A)
  fun j => j.elim (aeval (markedEntries mp B) p / aeval (markedEntries n H) p)
    ((jetMatrix B mp c).adjugate.mulVec ((jetMatrix H n c₀).mulVec (jetDirection ι κ A)))

theorem entry75JinDirection (hb : B.det = 1)
    {W : Type} {E : W → Type} [∀ v, Field (E v)]
    (σ : ∀ v, K →+* E v) (incl : ∀ v, A →+* E v) (z : MarkParam I J → A)
    (hz : ∀ j, z (lift j) = jinDirectionPoint p mp B c c₀ a j)
    (receiving : receivingJet p mp B c c₀ a =
      pureCoordinates (2 * degreeBound p) (jetDirection ι κ A)) :
    ∀ v i, eval (incl v ∘ z) (MvPolynomial.map (σ v)
      ((jinDirectionData ix lift (2 * degreeBound p) K).coeff i)) =
      σ v (pureCoordinates (2 * degreeBound p) (jetDirection ι κ K ∘ ix) i) := by
  intro v i
  have he := congrFun receiving (ix ∘ i)
  simp only [receivingJet,polyH,jetMatrix_det B mp c hb,one_pow,one_smul,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_self] at he
  have hzero : z (lift none) * ∏ j, z (lift (some (ix (i j)))) = 0 := by
    simp only [hz,jinDirectionPoint,Option.elim_none,Option.elim_some]
    exact he
  simp only [jinDirectionData,map_sub,map_C,map_mul,map_X,map_prod,eval_C,eval_X,Function.comp_apply]
  have h := congrArg (incl v) hzero
  rw [map_mul,map_prod,map_zero] at h
  rw [h,sub_zero]

#print axioms jinDirectionData
#print axioms entry75JinDirection
end
end Q484.CompareFull
