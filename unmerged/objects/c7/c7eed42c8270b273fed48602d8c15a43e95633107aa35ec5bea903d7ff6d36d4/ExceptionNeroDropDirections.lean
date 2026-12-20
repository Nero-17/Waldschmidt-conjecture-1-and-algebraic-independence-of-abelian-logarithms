import Q484.Crystal.ExceptionNeroDropLabels
namespace Q484.Crystal
variable {K : Type} [Field K]

theorem exceptionNeroInverseEntry (i j : Fin 2) :
    (fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} => g.val⁻¹ i j) ∈ neroDropLinear K := by
  let v : Fin 2 → K := if i = 0 then ![0,1] else ![-1,0]
  refine ⟨if j = 0 then v else -v, if j = 0 then 1 else 0, ?_⟩
  funext g
  rw [Matrix.inv_def, g.property, Ring.inverse_eq_inv, inv_one, one_smul]
  fin_cases i <;> fin_cases j <;>
    simp [v, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Each differentiated position adds exactly one linear factor. The
choice of directions and right vectors follows the fixed physical rows. -/
theorem exceptionNeroDropDirections [CharZero K] (p q : Fin 4 → K × K)
    (h : (exceptionFourMatrix p q).det ≠ 0) :
    ∃ r s : Fin 4 → Fin 5 → K,
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (r d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 0) ∧
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (s d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 1) ∧
      ∀ (t J l : ℕ) (d : Fin (t-J) → Fin 4)
        (v : Fin (t-J) → Fin 4 → Fin 2 → K) (j : Fin (t-J) → Fin 2)
        (a b : Fin J → Fin 2) (w : Fin (l-4*(t-J)) → Fin 2 → K)
        (e : Fin (l-4*(t-J)) → Fin 2),
        (∏ i, neroDropRead p q (r (d i)) (s (d i)) (v i) (j i)) *
        (∏ k, fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} => g.val.mulVec (w k) (e k)) *
        (∏ k, fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} => g.val⁻¹ (a k) (b k)) ∈
          Submodule.span K (exceptionFourWords (neroDropLinear K) {1}
            (3*(t-J)+(l-4*(t-J))+J)) := by
  obtain ⟨r,s,hr,hs,mix⟩ := exceptionNeroDropLabels p q h
  refine ⟨r,s,hr,hs,?_⟩
  intro t J l d v j a b w e
  apply exceptionNeroDegreeMul K (neroDropLinear K)
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      mix Finset.univ Finset.univ d v j (fun k g => g.val.mulVec (w k) (e k))
        (fun k _ => ⟨w k,e k,rfl⟩)
  · let f := fun k (g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1}) => g.val⁻¹ (a k) (b k)
    have one (k : Fin J) (_ : k ∈ Finset.univ) :
        f k ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} 1) :=
      Submodule.subset_span ⟨f k,exceptionNeroInverseEntry _ _,1,Set.mem_singleton _,mul_one _⟩
    simpa [f] using exceptionNeroDegreeProduct K (neroDropLinear K) Finset.univ (fun _ => 1) f one
#print axioms exceptionNeroDropDirections
end Q484.Crystal
