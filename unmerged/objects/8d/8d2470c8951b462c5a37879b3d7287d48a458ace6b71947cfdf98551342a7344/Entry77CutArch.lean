import Q484.Katz.Entry77CutClear
namespace Q484.Katz
open PowerSeries Q484.CrystalFull
set_option maxHeartbeats 1800000
variable {F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

private theorem cutMass (ψ : F →+* ℂ) (p : Polynomial F) (n : ℕ)
    (v : ℕ × ℕ → ℂ) {D : ℝ} (hd : 0 ≤ D)
    (hv : ∀ t : ℕ × ℕ, t.1+t.2=n → p.coeff t.1 ≠ 0 → ‖v t‖ ≤ D) :
    ‖∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, ψ (p.coeff t.1)*v t‖ ≤
      (∑ m ∈ p.support, ‖ψ (p.coeff m)‖)*D := by
  classical
  let s := Finset.HasAntidiagonal.antidiagonal n
  let g := fun m => ‖ψ (p.coeff m)‖
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t ∈ s, g t.1 * D := by
      refine Finset.sum_le_sum fun t ht => ?_
      by_cases h : p.coeff t.1 = 0
      · simp [g,h]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv t (by simpa using ht) h) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hd
      have inj : Set.InjOn Prod.fst (↑s : Set (ℕ × ℕ)) := by
        intro x hx y hy e
        have ex : x.1+x.2=n := by simpa [s] using hx
        have ey : y.1+y.2=n := by simpa [s] using hy
        exact Prod.ext e (by omega)
      rw [← Finset.sum_image inj]
      calc
        _ ≤ ∑ m ∈ s.image Prod.fst ∪ p.support, g m :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => norm_nonneg _)
        _ = _ := by
          symm
          apply Finset.sum_subset Finset.subset_union_right
          intro m _ hm
          simp [g,not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hm)]

theorem entry77ArchRec (ψ : F →+* ℂ) (z : ℕ → Fin 2 → Fin 2 → F)
    (P : Matrix (Fin 2) (Fin 2) (Polynomial F)) (Q : Polynomial F)
    (init : ∀ i j, z 0 i j = (1 : Matrix (Fin 2) (Fin 2) F) i j)
    (hq : Q.coeff 0 = 0)
    (ode : ∀ n i j, z (n+1) i j * ((n:F)+1) =
      (∑ l, ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, (P i l).coeff t.1 * z t.2 l j) +
      ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, Q.coeff t.1 * (z (t.2+1) i j * ((t.2:F)+1))) :
    ∃ D : ℝ, ∀ n i j, ‖ψ (z n i j)‖ ≤ D^n := by
  let mass := fun p : Polynomial F => ∑ m ∈ p.support, ‖ψ (p.coeff m)‖
  let D := 1 + (∑ i, ∑ l, mass (P i l)) + mass Q
  have pos (p) : 0 ≤ mass p := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hp (i) : 0 ≤ ∑ l, mass (P i l) := Finset.sum_nonneg (fun _ _ => pos _)
  have hD : 1 ≤ D := by unfold D; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hp i),pos Q]
  refine ⟨D,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro i j
      rw [init,Matrix.one_apply]
      split <;> simp
    | succ n =>
      intro i j
      have hd : 0 ≤ D^n := pow_nonneg (zero_le_one.trans hD) _
      have hmul : 0 < (n:ℝ)+1 := by positivity
      have prev (m : ℕ) (hm : m ≤ n) (l : Fin 2) : ‖ψ (z m l j)‖ ≤ D^n :=
        (ih m (by omega) l j).trans (pow_le_pow_right₀ hD hm)
      have eq := congrArg ψ (ode n i j)
      simp only [map_mul,map_sum,map_add,map_natCast,map_one] at eq
      apply le_of_mul_le_mul_right _ hmul
      have norm (k : ℕ) : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by
        rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
      rw [← norm n,← norm_mul,eq,norm n]
      apply (norm_add_le _ _).trans
      let T := D^n*((n:ℝ)+1)
      have ht : 0 ≤ T := mul_nonneg hd hmul.le
      have hcost : (∑ l, mass (P i l)) + mass Q ≤ D := by
        unfold D
        linarith [Finset.single_le_sum (f:=fun i => ∑ l, mass (P i l)) (fun i _ => hp i) (Finset.mem_univ i)]
      rw [pow_succ',mul_assoc D]
      apply le_trans _ (mul_le_mul_of_nonneg_right hcost ht)
      rw [add_mul,Finset.sum_mul]
      apply add_le_add
      · apply (norm_sum_le _ _).trans
        refine Finset.sum_le_sum fun l _ => ?_
        apply cutMass ψ (P i l) n (fun t => ψ (z t.2 l j)) ht
        intro t he _
        exact (prev t.2 (by omega) l).trans (le_mul_of_one_le_right hd (by simp))
      · apply cutMass ψ Q n (fun t => ψ (z (t.2+1) i j) * ((t.2:ℂ)+1)) ht
        intro t he hn
        have h : t.1 ≠ 0 := fun e => hn (e ▸ hq)
        rw [norm_mul,norm]
        exact mul_le_mul (prev (t.2+1) (by omega) i) (by gcongr; omega) (by positivity) hd
#print axioms entry77ArchRec
end Q484.Katz

