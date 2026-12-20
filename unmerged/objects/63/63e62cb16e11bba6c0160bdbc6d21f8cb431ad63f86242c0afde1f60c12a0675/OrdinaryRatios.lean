import Mathlib

namespace Q484.Unnumbered
open MvPolynomial
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
private abbrev Slots := Fin 2 × Fin 2
def ordinaryWeight (s : Fin 2 × Fin 2) : ℕ × ℕ :=
  if s.1 = 0 then (1,0) else (0,1)

private noncomputable def den : MvPolynomial Slots F := X (0,1) * X (1,1)
private noncomputable def chart (s : Slots) : MvPolynomial (Fin 2) F :=
  if s.2 = 0 then X s.1 else 1

private theorem clearRows (x : Slots → K) (hx : ∀ i, x (i,1) ≠ 0)
    (p : MvPolynomial (Fin 2) F) :
    ∃ (q : MvPolynomial Slots F) (n : ℕ), q.IsHomogeneous (2*n) ∧
      IsWeightedHomogeneous ordinaryWeight q (n,n) ∧ aeval (chart (F:=F)) q = p ∧
      aeval x q = (x (0,1) * x (1,1))^n * aeval (fun i => x (i,0) / x (i,1)) p := by
  have dh : (den (F:=F)).IsHomogeneous 2 :=
    (isHomogeneous_X F (0,1)).mul (isHomogeneous_X F (1,1))
  have dw : IsWeightedHomogeneous ordinaryWeight (den (F:=F)) (1,1) :=
    (isWeightedHomogeneous_X F ordinaryWeight (0,1)).mul
      (isWeightedHomogeneous_X F ordinaryWeight (1,1))
  have dc : aeval (chart (F:=F)) (den (F:=F)) = 1 := by simp [den,chart]
  have dx : aeval x (den (F:=F)) = x (0,1)*x (1,1) := by simp [den]
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c,0, isHomogeneous_C _ _,isWeightedHomogeneous_C _ _,by simp,by simp⟩
  | add p r hp hr =>
    obtain ⟨q,n,hq,wq,cq,eq⟩ := hp
    obtain ⟨s,m,hs,ws,cs,es⟩ := hr
    refine ⟨q * den^m + s * den^n,n+m,?_,?_,?_,?_⟩
    · rw [Nat.mul_add]
      apply (hq.mul (show (den (F:=F)^m).IsHomogeneous (2*m) by
        simpa [Nat.mul_comm] using dh.pow m)).add
      rw [Nat.add_comm]
      exact hs.mul (by simpa [Nat.mul_comm] using dh.pow n)
    · have hw (t : ℕ) : IsWeightedHomogeneous ordinaryWeight (den (F:=F)^t) (t,t) := by
        simpa [Prod.mk_smul_mk] using dw.pow t
      exact (wq.mul (hw m)).add (by simpa [add_comm] using ws.mul (hw n))
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,dc,cq,cs]
      simp
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,dx,eq,es,map_add,pow_add]
      ring
  | mul_X p i hp =>
    obtain ⟨q,n,hq,wq,cq,eq⟩ := hp
    refine ⟨q * (X (i,0) * X (1-i,1)),n+1,?_,?_,?_,?_⟩
    · rw [Nat.mul_succ]
      exact hq.mul ((isHomogeneous_X F _).mul (isHomogeneous_X F _))
    · have hw := (isWeightedHomogeneous_X F ordinaryWeight (i,0)).mul
        (isWeightedHomogeneous_X F ordinaryWeight (1-i,1))
      have hw' : ordinaryWeight (i,0) + ordinaryWeight (1-i,1) = (1,1) := by
        fin_cases i <;> rfl
      rw [hw'] at hw
      exact wq.mul hw
    · rw [map_mul,cq,map_mul,aeval_X,aeval_X]
      simp [chart]
    · rw [map_mul,eq,map_mul,aeval_X,aeval_X,map_mul,aeval_X,pow_succ]
      have h₀ := hx 0
      have h₁ := hx 1
      fin_cases i <;> norm_num <;> field_simp <;> ring

theorem ordinary_ratios (R₀ Bp : Matrix (Fin 2) (Fin 2) K)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) F) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0) :
    (∀ i j, (R₀ * Bp) i j ≠ 0) ∧
    AlgebraicIndependent F (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) := by
  have nz (i j : Fin 2) : (R₀ * Bp) i j ≠ 0 := by
    simpa only [aeval_X] using weighted (X (i,j)) 1 _ Nat.one_pos
      (isHomogeneous_X F _) (isWeightedHomogeneous_X F ordinaryWeight _) (X_ne_zero _)
  refine ⟨nz, algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨q,n,hq,wq,cq,eq⟩ := clearRows (fun s => (R₀ * Bp) s.1 s.2) (fun i => nz i 1) p
  by_contra ne
  have nq : q ≠ 0 := by intro h; rw [h,map_zero] at cq; exact ne cq.symm
  apply weighted (q * X (0,1)) (2*n+1) _ (by omega)
    (hq.mul (isHomogeneous_X F _)) (wq.mul (isWeightedHomogeneous_X F ordinaryWeight _))
    (mul_ne_zero nq (X_ne_zero _))
  rw [map_mul,eq,hp,mul_zero,zero_mul]

#print axioms ordinary_ratios
end Q484.Unnumbered
