import Q484.Crystal.ExceptionFourPolar
namespace Q484.Crystal
open Finset
variable {K R β S : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

theorem fourPolarReadTensor (p q : Fin 4 → K × K) (r : Fin 5 → K) :
    ∃ A : (Fin 4 → Fin 2) → R, ∀ z : Fin 4 → Fin 2 → R,
      (∑ x, A x * ∏ j, z j (x j)) = fourPolarRead p q r z := by
  choose B hB using fun i => fourPolarWordTensor (R := R) p q i
  refine ⟨fun x => ∑ i, r i • B i x, fun z => ?_⟩
  simp_rw [Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => by rw [← Finset.smul_sum, hB]

theorem fourPolarBlockTensor (p q : Fin 4 → K × K) (r s : Fin 5 → K) (a b : R) :
    ∃ A : (Fin 4 → Fin 2) → R, ∀ z : Fin 4 → Fin 2 → R,
      (∑ x, A x * ∏ j, z j (x j)) = fourPolarBlock p q r s a b z := by
  obtain ⟨A,hA⟩ := fourPolarReadTensor (R := R) p q r
  obtain ⟨B,hB⟩ := fourPolarReadTensor (R := R) p q s
  refine ⟨fun x => a * A x + b * B x, fun z => ?_⟩
  simp only [fourPolarBlock, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum, hA, hB]

def fourPolarPerm (p : S ≃ ((Fin n × Fin 4) ⊕ β)) :
    ((Fin n → Fin 4 → Fin 2) × (β → Fin 2)) ≃ (S → Fin 2) where
  toFun w x := Sum.elim (fun ij => w.1 ij.1 ij.2) w.2 (p x)
  invFun z := (fun i j => z (p.symm (.inl (i,j))), fun b => z (p.symm (.inr b)))
  left_inv w := by simp
  right_inv z := by
    funext s
    obtain ⟨v,rfl⟩ := p.symm.surjective s
    cases v <;> simp

theorem fourPolarProduct [Fintype S] [DecidableEq S] [Fintype β] [DecidableEq β]
    (p : S ≃ ((Fin n × Fin 4) ⊕ β))
    (F : Fin n → (Fin 4 → Fin 2 → R) → R)
    (tensor : ∀ i, ∃ B : (Fin 4 → Fin 2) → R, ∀ z : Fin 4 → Fin 2 → R,
      (∑ x, B x * ∏ j, z j (x j)) = F i z)
    (G : (β → Fin 2) → R) :
    ∃ A : (S → Fin 2) → R, ∀ z : S → Fin 2 → R,
      (∑ x, A x * ∏ j, z j (x j)) =
        (∑ y, G y * ∏ b, z (p.symm (.inr b)) (y b)) *
          ∏ i : Fin n, F i (fun r => z (p.symm (.inl (i,r)))) := by
  choose B hB using tensor
  let H := fun w : (Fin n → Fin 4 → Fin 2) × (β → Fin 2) =>
    G w.2 * ∏ i, B i (w.1 i)
  refine ⟨fun x => H ((fourPolarPerm p).symm x),fun z => ?_⟩
  rw [← (fourPolarPerm p).sum_comp, Fintype.sum_prod_type]
  simp_rw [Equiv.symm_apply_apply, ← hB]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← p.symm.prod_comp (fun j => z j (fourPolarPerm p (x,y) j)), Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp only [H, fourPolarPerm, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib]
  ring

#print axioms fourPolarBlockTensor
#print axioms fourPolarProduct
end Q484.Crystal
