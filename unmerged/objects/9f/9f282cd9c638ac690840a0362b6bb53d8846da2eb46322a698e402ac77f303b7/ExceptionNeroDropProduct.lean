import Q484.Crystal.ExceptionNeroDegreeProduct
import Q484.Crystal.ExceptionNeroDropInverse

namespace Q484.Crystal

def neroDropLinear (K : Type) [Field K] :
    Set ({M : Matrix (Fin 2) (Fin 2) K // M.det = 1} → K) :=
  {f | ∃ (v : Fin 2 → K) (j : Fin 2), f = fun g => g.val.mulVec v j}

theorem exceptionNeroDropDegree (K : Type) [Field K] :
    Submodule.span K (neroDropCubics K) ≤
      Submodule.span K (exceptionFourWords (neroDropLinear K) {1} 3) := by
  apply Submodule.span_le.mpr
  rintro f ⟨v,s,p,hs,rfl⟩
  let L := fun (k : Option (Fin 4)) (g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1}) =>
    g.val.mulVec (v k) (p k)
  have h (i) (_ : i ∈ s) : L i ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} 1) := by
    apply Submodule.subset_span
    exact ⟨L i, ⟨v i,p i,rfl⟩, 1, Set.mem_singleton _, mul_one _⟩
  have hp := exceptionNeroDegreeProduct K (neroDropLinear K) s (fun _ => 1) L h
  have e : (fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} =>
      ∏ k ∈ s, g.val.mulVec (v k) (p k)) = ∏ k ∈ s, L k := by
    funext g
    simp only [Finset.prod_apply, L]
  rw [e]
  simpa [hs] using hp

theorem exceptionNeroDropProduct {I K : Type} [Field K] (s : Finset I)
    (f : I → {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} → K)
    (h : ∀ i ∈ s, f i ∈ Submodule.span K (neroDropCubics K)) :
    (∏ i ∈ s, f i) ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} (3*s.card)) := by
  simpa [Nat.mul_comm] using exceptionNeroDegreeProduct K (neroDropLinear K) s (fun _ => 3) f
    (fun i hi => exceptionNeroDropDegree K (h i hi))

#print axioms exceptionNeroDropProduct
end Q484.Crystal
