import Mathlib
namespace Q484.Crystal
variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

theorem exceptionNeroSwapDet (M : I → Fin 2 → K) (p : I → Fin 2) (i j : I) (hij : i ≠ j) :
    (∏ k, M k (p k)) - (∏ k, M k (p (Equiv.swap i j k))) =
    (∏ k ∈ (Finset.univ.erase i).erase j, M k (p k)) *
      (M i (p i) * M j (p j) - M i (p j) * M j (p i)) := by
  have splitProd (q : I → Fin 2) :
      (∏ k, M k (q k)) = M i (q i) * (M j (q j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, M k (q k)) := by
    rw [Finset.mul_prod_erase _ (fun k => M k (q k)) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.mul_prod_erase _ (fun k => M k (q k)) (Finset.mem_univ i)]
  have rest : (∏ k ∈ (Finset.univ.erase i).erase j, M k (p (Equiv.swap i j k))) =
      ∏ k ∈ (Finset.univ.erase i).erase j, M k (p k) := by
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
    rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hki).1 hkj]
  rw [splitProd p, splitProd (fun k => p (Equiv.swap i j k)), rest,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem exceptionNeroSwapSL (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det = 1)
    (v : I → Fin 2 → K) (p : I → Fin 2) (i j : I) (hij : i ≠ j) :
    (∏ k, g.mulVec (v k) (p k)) - (∏ k, g.mulVec (v k) (p (Equiv.swap i j k))) =
    (∏ k ∈ (Finset.univ.erase i).erase j, g.mulVec (v k) (p k)) *
      (v i (p i) * v j (p j) - v i (p j) * v j (p i)) := by
  have pair (r s : Fin 2) :
      g.mulVec (v i) r * g.mulVec (v j) s - g.mulVec (v i) s * g.mulVec (v j) r =
        g.det * (v i r * v j s - v i s * v j r) := by
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [exceptionNeroSwapDet (fun k => g.mulVec (v k)) p i j hij, pair, hg, one_mul]

#print axioms exceptionNeroSwapSL
end Q484.Crystal

