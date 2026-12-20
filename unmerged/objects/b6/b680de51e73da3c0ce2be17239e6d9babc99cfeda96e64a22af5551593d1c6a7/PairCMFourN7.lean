import Q484.Crystal.PairCMSpecialN7

namespace Q484.Crystal

theorem pairCMFourN7 {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K) (d j : D)
    (z : K) (hz : z ≠ -z) (diag : A d = !![z,0;0,-z])
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q) :
    ∀ x : D, ∃ r s t u : ℚ, x = algebraMap ℚ D r + algebraMap ℚ D s * d +
      (algebraMap ℚ D t + algebraMap ℚ D u * d) * j := by
  have swap : A j * !![z,0;0,-z] = !![-z,0;0,z] * A j := by
    have h := congrArg A anti
    rw [map_mul, map_mul, map_neg, diag] at h
    rw [h]
    congr 1
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  obtain ⟨h₀,h₁⟩ := cm_anti_diagonal (A j) hz swap
  let f : (ℚ × ℚ) →ₗ[ℚ] D :=
    { toFun := fun x => x.1 • (1 : D) + x.2 • d
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intros; simp [smul_add,mul_smul] }
  have read (x y : ℚ × ℚ) (h : f x + f y * j = 0) : x = 0 := by
    have e := congrArg A h
    rw [map_add, map_mul, map_zero] at e
    have ev (u : ℚ × ℚ) : A (f u) = u.1 • (1 : Matrix (Fin 2) (Fin 2) K) +
        u.2 • !![z,0;0,-z] := by
      change A (u.1 • (1 : D) + u.2 • d) = _
      rw [map_add, map_smul, map_smul, map_one, diag]
    rw [ev,ev] at e
    have a := congrArg (fun B : Matrix (Fin 2) (Fin 2) K => B 0 0) e
    have b := congrArg (fun B : Matrix (Fin 2) (Fin 2) K => B 1 1) e
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] at a b
    simp [h₀,h₁,Algebra.smul_def] at a b
    have hs : algebraMap ℚ K x.2 = 0 := by
      apply (mul_eq_zero.mp (show algebraMap ℚ K x.2 * (z - -z) = 0 by
        linear_combination a - b)).resolve_right (sub_ne_zero.mpr hz)
    have hr : algebraMap ℚ K x.1 = 0 := by
      simp only [hs,zero_mul,add_zero] at a
      exact a
    exact Prod.ext ((algebraMap ℚ K).injective (hr.trans (map_zero _).symm))
      ((algebraMap ℚ K).injective (hs.trans (map_zero _).symm))
  let g : ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] D :=
    { toFun := fun x => f x.1 + f x.2 * j
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]; abel
      map_smul' := by intros; simp [smul_add,smul_mul_assoc] }
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    rintro ⟨x,y⟩ h
    change f x + f y * j = 0 at h
    have hx := read x y h
    rw [hx,map_zero,zero_add] at h
    have hy : f y = 0 := by
      have e := congrArg (fun u => u * j) h
      change f y * j * j = 0 * j at e
      rw [mul_assoc,sq,zero_mul,← Algebra.commutes,← Algebra.smul_def] at e
      exact (smul_eq_zero.mp e).resolve_left hq
    have hy' := read y 0 (by rw [hy,map_zero,zero_mul,zero_add])
    exact Prod.ext hx hy'
  have hd : Module.finrank ℚ ((ℚ × ℚ) × (ℚ × ℚ)) = Module.finrank ℚ D := by
    simp [Module.finrank_prod,dim]
  intro x
  obtain ⟨⟨⟨r,s⟩,⟨t,u⟩⟩,h⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi x
  refine ⟨r,s,t,u,?_⟩
  simpa [g,f,Algebra.smul_def] using h.symm

#print axioms pairCMFourN7
end Q484.Crystal
