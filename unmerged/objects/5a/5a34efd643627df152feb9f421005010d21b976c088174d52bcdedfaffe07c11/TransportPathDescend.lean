import Q484.CrystalFull.TransportLineEndpoint
namespace Q484.CrystalFull
open PowerSeries
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
set_option maxHeartbeats 3000000
set_option Elab.async false
theorem transport_path_descend (ι : K →+* E)
    (M : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries E))
    (init : L.map constantCoeff = 1)
    (flow : L.map derivative = M.map (PowerSeries.map ι) * L) :
    ∃ P : Matrix (Fin 2) (Fin 2) (PowerSeries K),
      P.map (PowerSeries.map ι) = L ∧ P.map constantCoeff = 1 ∧ P.map derivative = M * P := by
  have co (n : ℕ) (i j : Fin 2) : coeff n (L i j) ∈ ι.range := by
    induction n using Nat.strong_induction_on generalizing i j with
    | ind n ih =>
      cases n with
      | zero =>
        have hi : constantCoeff (L i j) = (1 : Matrix (Fin 2) (Fin 2) E) i j :=
          congrArg (fun A => A i j) init
        rw [coeff_zero_eq_constantCoeff,hi,Matrix.one_apply]
        split
        · exact ι.range.one_mem
        · exact ι.range.zero_mem
      | succ n =>
        have eq : derivative (L i j) = ∑ k, PowerSeries.map ι (M i k) * L k j :=
          congrArg (fun A => A i j) flow
        have hm : coeff n (derivative (L i j)) ∈ ι.range := by
          rw [eq,map_sum]
          refine ι.range.sum_mem fun k _ => ?_
          rw [coeff_mul]
          refine ι.range.sum_mem fun a ha => ι.range.mul_mem ?_ ?_
          · rw [coeff_map]
            exact ⟨_,rfl⟩
          · have he : a.1 + a.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
            exact ih a.2 (by omega) k j
        rw [coeff_derivative] at hm
        obtain ⟨x,hx⟩ := hm
        refine ⟨x / ((n:K)+1),?_⟩
        rw [map_div₀,hx,map_add,map_natCast,map_one,mul_div_cancel_right₀]
        exact_mod_cast Nat.succ_ne_zero n
  choose a ha using (show ∀ n i j, ∃ x, ι x = coeff n (L i j) from co)
  let P := Matrix.of fun i j => PowerSeries.mk (fun n => a n i j)
  have eq : P.map (PowerSeries.map ι) = L := by
    ext i j n
    simp only [P,Matrix.map_apply,Matrix.of_apply,coeff_map,coeff_mk,ha]
  refine ⟨P,eq,?_,?_⟩
  · subst L
    apply Matrix.ext
    intro i j
    apply ι.injective
    have e := congrArg (fun A => A i j) init
    simpa [Matrix.one_apply,apply_ite ι,← coeff_zero_eq_constantCoeff,coeff_map] using e
  · subst L
    rw [← Matrix.map_mul] at flow
    apply Matrix.ext
    intro i j
    ext n
    apply ι.injective
    have e := congrArg (fun A => coeff n (A i j)) flow
    simpa only [Matrix.map_apply,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one] using e
#print axioms transport_path_descend
end Q484.CrystalFull
