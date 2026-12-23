import Q484.Unnumbered.SixOutside
import Q484.Unnumbered.SixVandermonde

namespace Q484.Tensor
open Q484.Stopping
local notation "I₃" => Fin 3 × Fin 3

def u26Sym (N : ℕ) : AddSubgroup (I₃ → ZMod N) where
  carrier := {x | ∀ i j, x (i,j) = x (j,i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i j
    exact congrArg₂ (· + ·) (hx i j) (hy i j)
  neg_mem' := by
    intro x hx i j
    exact congrArg Neg.neg (hx i j)

theorem u26_char {N m : ℕ} [NeZero N]
    (S : AddSubgroup (I₃ → ZMod N)) [Fintype S] (b : ℂ)
    (U : Matrix (Multiplicative (I₃ → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : I₃ => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (I₃ → ZMod N) ≃+ (I₃ → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l)) :
    (S ⊔ u26Sym N).index = 1 ∧ (S.map g.toAddMonoidHom ⊔ u26Sym N).index = 1 := by
  let h := sepZ (2*Real.pi*Complex.I) b
  have hs : h.transpose = h := by
    apply Matrix.ext
    intro i j
    exact mul_comm _ _
  have hc := sepConditioned_of_sampleJets S h U hU
  have ht (i j : Fin 3) :
      (fun k : I₃ => (symmetricEntry i j k.1 k.2 : ZMod N)) ∈ u26Sym N := by
    intro a b
    simp [symmetricEntry, and_comm, or_comm]
  have aux (e : (I₃ → ZMod N) ≃+ (I₃ → ZMod N))
      (A : Matrix (Fin 3) (Fin 3) (ZMod N))
      (he : ∀ x i j, e x (i,j) = ∑ k, ∑ l, A i k * A j l * x (k,l)) :
      (S.map e.toAddMonoidHom ⊔ u26Sym N).index = 1 := by
    by_contra hn
    exact six_outside S _ h hs hc e A he
      (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨AddSubgroup.index_ne_zero_of_finite, hn⟩) ht
  refine ⟨?_, aux g M hg⟩
  have h1 := aux (AddEquiv.refl _) 1 (by
    intro x i j
    simp [Matrix.one_apply, ite_mul])
  change (S.map (AddMonoidHom.id _) ⊔ u26Sym N).index = 1 at h1
  simpa using h1
#print axioms u26_char
end Q484.Tensor
