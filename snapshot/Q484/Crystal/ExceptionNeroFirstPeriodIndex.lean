import Mathlib

namespace Q484.Crystal.NeroFirstCopy

set_option maxHeartbeats 1200000

theorem firstPeriodIndex {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (exp : ℂ →+ G) (exp' : ℂ →+ H) (f : G →+ H)
    (Λ Λ' : ℤ × ℤ →+ ℂ) (c : ℂ) (hc : c ≠ 0)
    (R : Matrix (Fin 2) (Fin 2) ℤ) (m : ℕ)
    (src : ∀ z, exp z = 0 ↔ ∃ u, Λ u = z)
    (tgt : ∀ z, exp' z = 0 ↔ ∃ u, Λ' u = z)
    (surj : Function.Surjective exp) (inj : Function.Injective Λ)
    (inj' : Function.Injective Λ')
    (natural : ∀ z, f (exp z) = exp' (c*z))
    (period : ∀ x y : ℤ, c * Λ (x,y) =
      Λ' (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (orient : 0 ≤ R.det) (degree : Nat.card f.ker = m^2) :
    R.det = (m : ℤ)^2 := by
  let P : (Fin 2 → ℤ) →+ G :=
    { toFun := fun u => exp (Λ' (u 0,u 1) / c)
      map_zero' := by
        change exp (Λ' 0 / c) = 0
        rw [map_zero,zero_div,map_zero]
      map_add' := by
        intro u v
        change exp (Λ' ((u 0,u 1) + (v 0,v 1)) / c) = _
        rw [map_add,add_div,map_add] }
  have ran : P.range = f.ker := by
    ext g
    constructor
    · rintro ⟨u,rfl⟩
      change f (exp (Λ' (u 0,u 1) / c)) = 0
      rw [natural,mul_div_cancel₀ _ hc]
      exact (tgt _).mpr ⟨_,rfl⟩
    · intro hg
      obtain ⟨z,rfl⟩ := surj g
      change f (exp z) = 0 at hg
      rw [natural] at hg
      obtain ⟨⟨x,y⟩,h⟩ := (tgt _).mp hg
      refine ⟨![x,y],?_⟩
      change exp (Λ' (x,y) / c) = exp z
      rw [h,mul_div_cancel_left₀ _ hc]
  let T := R.mulVecLin
  have action (v : Fin 2 → ℤ) : Λ' (T v 0,T v 1) = c * Λ (v 0,v 1) := by
    rw [period]
    simp [T,Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hi : Function.Injective T := by
    intro u v e
    have he := action u
    rw [e,action] at he
    have eq := inj (mul_left_cancel₀ hc he)
    funext i
    fin_cases i
    · exact (congrArg Prod.fst eq).symm
    · exact (congrArg Prod.snd eq).symm
  have ker : P.ker = (LinearMap.range T).toAddSubgroup := by
    ext u
    change exp (Λ' (u 0,u 1) / c) = 0 ↔ ∃ v, T v = u
    rw [src]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩
      refine ⟨![x,y],?_⟩
      have he := action ![x,y]
      change _ = c * Λ (x,y) at he
      rw [h,mul_div_cancel₀ _ hc] at he
      have eq := inj' he
      funext i
      fin_cases i
      · exact congrArg Prod.fst eq
      · exact congrArg Prod.snd eq
    · rintro ⟨v,rfl⟩
      exact ⟨(v 0,v 1),by rw [action,mul_div_cancel_left₀ _ hc]⟩
  let b := Pi.basisFun ℤ (Fin 2)
  let t := b.map (LinearEquiv.ofInjective T hi)
  have h : (LinearMap.range T).toAddSubgroup.index = m^2 := by
    rw [← ker,AddSubgroup.index_ker,ran,degree]
  rw [AddSubgroup.index_eq_natAbs_det b _ t] at h
  have e : b.det (fun i => (t i : Fin 2 → ℤ)) = R.det := by
    change (Pi.basisFun ℤ (Fin 2)).det (fun i => T (b i)) = _
    rw [Pi.basisFun_det]
    simp [T,b]
    exact Matrix.det_transpose R
  rw [e] at h
  have hx := congrArg (fun n : ℕ => (n : ℤ)) h
  simpa [Int.natCast_natAbs, abs_of_nonneg orient] using hx

#print axioms firstPeriodIndex
end Q484.Crystal.NeroFirstCopy
