import Q484.Unnumbered.AppA

namespace Q484.Tensor
open Q484.Stopping

variable {κ : Type} [Fintype κ] {n : ℕ}

theorem sepIntegralSpan (a : Fin n → κ → ℤ) (X : κ → ℤ)
    (hx : integralForm ℂ X ∈ Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i))) :
    sepInSpan a X := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℂ) ≠ 0)
  have hmul (r : ℤ) (u : ℂ) : f (u*r) = f u * r := by
    simpa [zsmul_eq_mul,mul_comm] using map_zsmul f r u
  have eq (j : κ) : ∑ i, f (c i) * (a i j : ℚ) = (X j : ℚ) := by
    have h : ∑ i, c i * (a i j : ℂ) = (X j : ℂ) := by
      simpa [LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using
        LinearMap.congr_fun hc (Pi.single j 1)
    have hh := congrArg f h
    rw [map_sum] at hh
    simp_rw [hmul] at hh
    rw [hh]
    simpa [hf] using hmul (X j) 1
  let d : ℤ := ∏ i, ((f (c i)).den : ℤ)
  have hd : 0 < d := Finset.prod_pos fun i _ => by exact_mod_cast (f (c i)).den_pos
  have hdiv (i : Fin n) : ((f (c i)).den : ℤ) ∣ d :=
    Finset.dvd_prod_of_mem (fun k => ((f (c k)).den : ℤ)) (Finset.mem_univ i)
  choose t ht using hdiv
  let z : Fin n → ℤ := fun i => (f (c i)).num * t i
  have hz (i : Fin n) : (d : ℚ) * f (c i) = (z i : ℚ) := by
    simp only [z,ht i,Int.cast_mul,Int.cast_natCast]
    rw [show ((f (c i)).den : ℚ) * t i * f (c i) =
      f (c i) * (f (c i)).den * t i by ring,Rat.mul_den_eq_num]
  refine ⟨d,hd.ne',(Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z,?_⟩⟩
  funext j
  apply Int.cast_injective (α := ℚ)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,
    ← hz,mul_assoc,← Finset.mul_sum,eq]

end Q484.Tensor
