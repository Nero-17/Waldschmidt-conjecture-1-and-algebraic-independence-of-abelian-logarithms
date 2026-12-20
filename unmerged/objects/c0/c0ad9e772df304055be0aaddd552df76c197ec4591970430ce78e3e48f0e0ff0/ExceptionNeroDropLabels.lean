import Q484.Crystal.ExceptionNeroDropMixed

namespace Q484.Crystal

theorem exceptionNeroDropLabels {K : Type} [Field K] [CharZero K]
    (p q : Fin 4 → K × K) (h : (exceptionFourMatrix p q).det ≠ 0) :
    ∃ r s : Fin 4 → Fin 5 → K,
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (r d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 0) ∧
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (s d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 1) ∧
      ∀ {I J : Type} (t : Finset I) (w : Finset J) (d : I → Fin 4)
        (v : I → Fin 4 → Fin 2 → K) (j : I → Fin 2)
        (L : J → {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} → K),
        (∀ k ∈ w, L k ∈ neroDropLinear K) →
        (∏ i ∈ t, neroDropRead p q (r (d i)) (s (d i)) (v i) (j i)) * (∏ k ∈ w, L k) ∈
          Submodule.span K (exceptionFourWords (neroDropLinear K) {1} (3*t.card + w.card)) := by
  choose r s H using fun d : Fin 4 => exceptionNeroDropMixed p q h d.val (3-d.val) (by omega)
  refine ⟨r, s, fun d => (H d).1, fun d => (H d).2.1, ?_⟩
  intro I J t w d v j L hL
  let F := fun i => neroDropRead p q (r (d i)) (s (d i)) (v i) (j i)
  have single (i : I) (_ : i ∈ t) :
      F i ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} 3) := by
    have hi := (H (d i)).2.2 ({()} : Finset Unit) (∅ : Finset Unit)
      (fun _ => v i) (fun _ => j i) (fun _ => 1) (by simp)
    simpa [F] using hi
  apply exceptionNeroDegreeMul K (neroDropLinear K)
  · simpa [Nat.mul_comm, F] using
      exceptionNeroDegreeProduct K (neroDropLinear K) t (fun _ => 3) F single
  · have step (k : J) (hk : k ∈ w) :
        L k ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} 1) :=
      Submodule.subset_span ⟨L k, hL k hk, 1, Set.mem_singleton _, mul_one _⟩
    simpa using exceptionNeroDegreeProduct K (neroDropLinear K) w (fun _ => 1) L step

#print axioms exceptionNeroDropLabels
end Q484.Crystal
