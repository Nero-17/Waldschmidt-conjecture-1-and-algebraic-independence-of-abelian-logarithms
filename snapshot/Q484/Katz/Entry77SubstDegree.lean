import Q484.Katz.Entry77Subst
import Q484.HeightFull.ChosenIdealClear

namespace Q484.Katz
open MvPolynomial Q484.HeightGrid NumberField
variable {F : Type} [Field F]
set_option maxHeartbeats 1500000

theorem entry77SubstVars_degree (e : Fin 5 ↪ Entry77V) (i : Entry77V) :
    (entry77SubstVars (F := F) e i).totalDegree ≤ 5 := by
  let U := fun i => !![(1 : MvPolynomial Entry77V F), X (e i); 0, 1]
  let L := fun i => !![(1 : MvPolynomial Entry77V F), 0; X (e i), 1]
  have hu (i : Fin 5) (a b : Fin 2) : (U i a b).totalDegree ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [U]
  have hl (i : Fin 5) (a b : Fin 2) : (L i a b).totalDegree ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp [L]
  have mul {m n : ℕ} {A B : Matrix (Fin 2) (Fin 2) (MvPolynomial Entry77V F)}
      (ha : ∀ a b, (A a b).totalDegree ≤ m) (hb : ∀ a b, (B a b).totalDegree ≤ n)
      (a b : Fin 2) : ((A * B) a b).totalDegree ≤ m + n := by
    rw [Matrix.mul_apply]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (ha a k) (hb k b)))
  rcases i with (⟨a,b⟩ | j) | k
  · exact mul (mul (mul (mul (hu 0) (hl 1)) (hu 2)) (hl 3)) (hu 4) a b
  · exact Empty.elim j
  · exact (show (0 : MvPolynomial Entry77V F).totalDegree ≤ 5 by simp)

theorem entry77Subst_degree (e : Fin 5 ↪ Entry77V) (p : MvPolynomial Entry77V F) :
    (entry77Subst e p).totalDegree ≤ 5 * p.totalDegree := by
  classical
  let Z := entry77SubstVars (F := F) e
  change (aeval Z p).totalDegree ≤ _
  conv_lhs => rw [p.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro d hd
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (p.coeff d) : MvPolynomial Entry77V F).totalDegree +
    (∏ i ∈ d.support, Z i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add,Nat.mul_comm 5]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h := Nat.mul_le_mul_right 5 (show (∑ i ∈ d.support, d i) ≤ p.totalDegree from le_totalDegree hd)
  rw [Finset.sum_mul] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  exact (totalDegree_pow _ _).trans (by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (d i) (entry77SubstVars_degree (F:=F) e i))

theorem entry77Subst_clear [NumberField F] (e : Fin 5 ↪ Entry77V)
    {D : Ideal (𝓞 F)} {p : MvPolynomial Entry77V F} (hp : gridIdealClear D p) :
    gridIdealClear D (entry77Subst e p) := by
  classical
  let φ := algebraMap (𝓞 F) F
  let U := fun i => !![(1 : MvPolynomial Entry77V (𝓞 F)), X (e i); 0, 1]
  let L := fun i => !![(1 : MvPolynomial Entry77V (𝓞 F)), 0; X (e i), 1]
  let Z₀ : Entry77V → MvPolynomial Entry77V (𝓞 F) :=
    Sum.elim (Sum.elim (fun ij => (U 0 * L 1 * U 2 * L 3 * U 4) ij.1 ij.2) (fun _ => 0)) (fun _ => 0)
  have vars (i : Entry77V) : MvPolynomial.map φ (Z₀ i) = entry77SubstVars e i := by
    rcases i with (⟨a,b⟩ | j) | k
    · fin_cases a <;> fin_cases b <;> simp [Z₀,U,L,entry77SubstVars,
        entry77SubstVars.entry77PtRing,Matrix.mul_apply,Fin.sum_univ_two]
    · exact Empty.elim j
    · exact map_zero (MvPolynomial.map φ)
  have commute (b : MvPolynomial Entry77V (𝓞 F)) :
      aeval (entry77SubstVars e) (MvPolynomial.map φ b) = MvPolynomial.map φ (aeval Z₀ b) := by
    induction b using MvPolynomial.induction_on with
    | C a => simp [aeval_C]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_X,map_mul,aeval_X,hp,map_mul,aeval_X,map_mul,vars]
  intro m a ha
  obtain ⟨b,hb⟩ := hp.integralLift ha
  refine ⟨(aeval Z₀ b).coeff m,?_⟩
  change φ a * (aeval (entry77SubstVars e) p).coeff m = φ ((aeval Z₀ b).coeff m)
  rw [← coeff_C_mul,← coeff_map,← commute,← hb,map_mul,aeval_C]
  rfl

#print axioms entry77Subst_degree
#print axioms entry77Subst_clear
end Q484.Katz
