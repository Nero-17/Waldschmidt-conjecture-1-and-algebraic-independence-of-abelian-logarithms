import Q484.Crystal.ExceptionNeroDropProduct

namespace Q484.Crystal
open scoped Matrix
variable {K : Type} [Field K]

noncomputable def neroDropRead (p q : Fin 4 → K × K) (r s : Fin 5 → K)
    (v : Fin 4 → Fin 2 → K) (j : Fin 2)
    (g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1}) : K :=
  ((g.val)⁻¹).mulVec ![fourPolarRead p q r (fun i => g.val.mulVec (v i)),
    fourPolarRead p q s (fun i => g.val.mulVec (v i))] j

/-- Both readouts are fixed before choosing the number of blocks, their
right vectors, the output coordinates, and the remaining linear slots. -/
theorem exceptionNeroDropMixed [CharZero K]
    (p q : Fin 4 → K × K) (h : (exceptionFourMatrix p q).det ≠ 0)
    (a b : ℕ) (hab : a + b = 3) :
    ∃ r s : Fin 5 → K,
      (∀ u : Fin 2 → K, fourPolarRead p q r (fun _ => u) = u 0^a*u 1^b*u 0) ∧
      (∀ u : Fin 2 → K, fourPolarRead p q s (fun _ => u) = u 0^a*u 1^b*u 1) ∧
      ∀ {I J : Type} (t : Finset I) (w : Finset J)
        (v : I → Fin 4 → Fin 2 → K) (j : I → Fin 2)
        (L : J → {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} → K),
        (∀ k ∈ w, L k ∈ neroDropLinear K) →
        (∏ i ∈ t, neroDropRead p q r s (v i) (j i)) * (∏ k ∈ w, L k) ∈
          Submodule.span K (exceptionFourWords (neroDropLinear K) {1} (3*t.card + w.card)) := by
  obtain ⟨r, s, hr, hs, hd⟩ := exceptionNeroDropInverse p q h a b hab
  refine ⟨r, s, hr, hs, ?_⟩
  intro I J t w v j L hL
  apply exceptionNeroDegreeMul K (neroDropLinear K)
  · exact exceptionNeroDropProduct t (fun i => neroDropRead p q r s (v i) (j i))
      (fun i _ => hd (v i) (j i))
  · have step (k : J) (hk : k ∈ w) :
        L k ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} 1) :=
      Submodule.subset_span ⟨L k, hL k hk, 1, Set.mem_singleton _, mul_one _⟩
    simpa using exceptionNeroDegreeProduct K (neroDropLinear K) w (fun _ => 1) L step

#print axioms exceptionNeroDropMixed
end Q484.Crystal
