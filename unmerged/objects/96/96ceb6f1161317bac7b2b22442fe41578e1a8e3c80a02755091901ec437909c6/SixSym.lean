import Q484.Unnumbered.Expansion
import Mathlib
namespace Q484.Tensor
variable {N : ℕ}

theorem symmetric_mem_of_entries (T : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (ht : ∀ i j : Fin 3, (fun k : Fin 3 × Fin 3 => (symmetricEntry i j k.1 k.2 : ZMod N)) ∈ T)
    (X : Fin 3 × Fin 3 → ZMod N) (hX : ∀ i j, X (i,j) = X (j,i)) : X ∈ T := by
  let A := fun i j : Fin 3 => fun k : Fin 3 × Fin 3 =>
    X (i,j) * (symmetricEntry i j k.1 k.2 : ZMod N)
  have ha (i j : Fin 3) : A i j ∈ T := by
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective (X (i,j))
    have he : A i j = z • (fun k : Fin 3 × Fin 3 => (symmetricEntry i j k.1 k.2 : ZMod N)) := by
      funext k
      simp only [A,Pi.smul_apply,zsmul_eq_mul,hz]
    rw [he]
    exact T.zsmul_mem (ht i j) z
  have eq : X = A 0 0 + A 0 1 + A 0 2 + A 1 1 + A 1 2 + A 2 2 := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [A,symmetricEntry] <;> apply hX
  rw [eq]
  repeat' first | apply T.add_mem | exact ha _ _

theorem sixSym_mem (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (T : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (ht : ∀ i j : Fin 3, (fun k : Fin 3 × Fin 3 => (symmetricEntry i j k.1 k.2 : ZMod N)) ∈ T)
    (i j : Fin 3) :
    g (fun k : Fin 3 × Fin 3 => (symmetricEntry i j k.1 k.2 : ZMod N)) ∈ T := by
  apply symmetric_mem_of_entries T ht
  intro a b
  rw [hg,hg,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have hs : symmetricEntry i j k l = symmetricEntry i j l k := by
    unfold symmetricEntry
    simp only [and_comm,or_comm]
    grind
  simp only [hs,mul_comm (M a k) (M b l)]

#print axioms sixSym_mem
end Q484.Tensor

