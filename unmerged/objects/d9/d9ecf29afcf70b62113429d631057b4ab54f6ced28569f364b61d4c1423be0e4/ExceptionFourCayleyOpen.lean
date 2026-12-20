import Q484.CrystalFull.ManyCharts
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial
variable {σ K : Type} [Field K] [CharZero K]

theorem fourCayleyGrid {ι : Type} (N : ℕ) (hn : 0 < N)
    (p : MvPolynomial ι K) (hp : p ≠ 0) :
    ∃ z : ι → ℤ, aeval (fun i => (N : K) * (z i : K)) p ≠ 0 := by
  have h : (N : K) ≠ 0 := by exact_mod_cast hn.ne'
  by_contra! bad
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℤ => (N : K) * (n : K)))
    (fun _ => Set.infinite_range_of_injective (fun _ _ e =>
      Int.cast_injective (mul_left_cancel₀ h e)))
  intro x hx
  have hh : ∀ i, ∃ z : ℤ, (N : K) * (z : K) = x i := fun i => hx i (Set.mem_univ i)
  choose z hz using hh
  rw [map_zero, ← funext hz]
  simpa only [aeval_eq_eval] using bad z

theorem fourCayleyOpen [Fintype σ] (P : MvPolynomial (Slots σ) K)
    (B : σ → Frame K) (det : ∀ i, (B i).det = 1)
    (hp : aeval (entries B) P ≠ 0) :
    ∃ T : σ → Frame K, (∀ i, (T i).det = 1) ∧
      (∀ i, 2 + T i 0 0 + T i 1 1 ≠ 0) ∧ aeval (entries T) P ≠ 0 := by
  classical
  let b : σ → Bool := fun i => decide (B i 0 0 ≠ 0)
  have pivot (i : σ) : chart b B (i,0) ≠ 0 := by
    by_cases h : B i 0 0 = 0
    · have h' : B i 0 1 ≠ 0 := by
        intro e
        have H := det i
        simp [Matrix.det_fin_two,h,e] at H
      simpa [chart,chartIndex,b,entries,h] using h'
    · simpa [chart,chartIndex,b,entries,h] using h
  let R : MvPolynomial (Slots σ) K := ∏ i : σ, (2 + X (i,0,0) + X (i,1,1))
  obtain ⟨q,d,hq,hd⟩ := clearCharts b P
  obtain ⟨r,e,hr,he⟩ := clearCharts b R
  have qn : q ≠ 0 := by
    intro h
    have g := hq K B det
    rw [h,map_zero] at g
    exact (mul_ne_zero hp (hd K _ pivot)) g.symm
  have rn : r ≠ 0 := by
    let U : σ → Frame K := fun _ => !![1,1;0,1]
    have hu (i : σ) : (U i).det = 1 := by simp [U,Matrix.det_fin_two]
    have hh (i : σ) : chart b U (i,0) ≠ 0 := by
      cases h : b i <;> simp [chart,chartIndex,entries,h,U]
    have hR : aeval (entries U) R ≠ 0 := by
      simp only [R,map_prod,map_add,map_ofNat,aeval_X]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      norm_num [entries,U]
    intro h
    have g := hr K U hu
    rw [h,map_zero] at g
    exact (mul_ne_zero hR (he K _ hh)) g.symm
  have ex : ∃ x : σ × Fin 3 → K, (∀ i, x (i,0) ≠ 0) ∧ aeval x (q*r) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero qn rn
    apply MvPolynomial.funext_set (fun _ => {a : K | a ≠ 0})
      (fun _ => (Set.finite_singleton (0 : K)).infinite_compl)
    intro x hx
    rw [map_zero]
    simpa only [aeval_eq_eval] using h x (fun i => hx _ (Set.mem_univ _))
  obtain ⟨x,hx,hqr⟩ := ex
  let T : σ → Frame K := fun i => if b i then
    !![x (i,0),x (i,1);x (i,2),(1+x (i,1)*x (i,2))/x (i,0)]
    else !![x (i,1),x (i,0);(x (i,1)*x (i,2)-1)/x (i,0),x (i,2)]
  have ht (i : σ) : (T i).det = 1 := by
    cases hb : b i <;> simp [T,hb,Matrix.det_fin_two,mul_div_cancel₀ _ (hx i)]
  have eq : chart b T = x := by
    funext ⟨i,j⟩
    cases hb : b i <;> fin_cases j <;> simp [chart,chartIndex,entries,T,hb]
  rw [← eq,map_mul,hq K T ht,hr K T ht] at hqr
  refine ⟨T,ht,?_,left_ne_zero_of_mul (left_ne_zero_of_mul hqr)⟩
  have hn := left_ne_zero_of_mul (right_ne_zero_of_mul hqr)
  simp only [R,map_prod,map_add,map_ofNat,aeval_X] at hn
  exact fun i => Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)

#print axioms fourCayleyGrid
#print axioms fourCayleyOpen
end Q484.Crystal
