import JLAppCollision

namespace Q484.JAppEarly

open Matrix

variable {N : ℕ}

def symmetricTensors (N : ℕ) : AddSubgroup (Fin 3 → Fin 3 → ZMod N) where
  carrier := {x | ∀ i j, x i j = x j i}
  zero_mem' := by intro i j; rfl
  add_mem' := by
    intro x y hx hy i j
    change x i j + y i j = x j i + y j i
    rw [hx i j, hy i j]
  neg_mem' := by
    intro x hx i j
    change -x i j = -x j i
    rw [hx i j]

def tensorSquareRelabel (g : Matrix (Fin 3) (Fin 3) (ZMod N)) :
    (Fin 3 → Fin 3 → ZMod N) →+ (Fin 3 → Fin 3 → ZMod N) where
  toFun x := fun i j => (g * Matrix.of x * gᵀ) i j
  map_zero' := by
    funext i j
    change (g * (0 : Matrix (Fin 3) (Fin 3) (ZMod N)) * gᵀ) i j = 0
    simp
  map_add' := by
    intro x y
    funext i j
    change (g * (Matrix.of x + Matrix.of y) * gᵀ) i j =
      (g * Matrix.of x * gᵀ) i j + (g * Matrix.of y * gᵀ) i j
    rw [mul_add, add_mul, Matrix.add_apply]

theorem tensorSquare_preserves_symmetry
    (g : Matrix (Fin 3) (Fin 3) (ZMod N))
    {x : Fin 3 → Fin 3 → ZMod N} (hx : x ∈ symmetricTensors N) :
    tensorSquareRelabel g x ∈ symmetricTensors N := by
  have tx : (Matrix.of x)ᵀ = Matrix.of x := by
    ext i j
    exact hx j i
  have ts : (g * Matrix.of x * gᵀ)ᵀ = g * Matrix.of x * gᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      tx, Matrix.mul_assoc]
  intro i j
  exact congrArg (fun A : Matrix (Fin 3) (Fin 3) (ZMod N) => A j i) ts

theorem tensorSquare_cancel
    (g k : Matrix (Fin 3) (Fin 3) (ZMod N)) (hg : g * k = 1)
    (x : Fin 3 → Fin 3 → ZMod N) :
    tensorSquareRelabel g (tensorSquareRelabel k x) = x := by
  have ht : kᵀ * gᵀ = 1 := by
    rw [← Matrix.transpose_mul, hg, Matrix.transpose_one]
  funext i j
  change (g * (k * Matrix.of x * kᵀ) * gᵀ) i j = x i j
  rw [← Matrix.mul_assoc g, ← Matrix.mul_assoc g k, hg, one_mul,
    Matrix.mul_assoc, ht, mul_one, Matrix.of_apply]

theorem tensorSquare_symmetry_iff
    (g k : Matrix (Fin 3) (Fin 3) (ZMod N)) (hk : k * g = 1)
    (x : Fin 3 → Fin 3 → ZMod N) :
    tensorSquareRelabel g x ∈ symmetricTensors N ↔ x ∈ symmetricTensors N := by
  refine ⟨fun hx => ?_, tensorSquare_preserves_symmetry g⟩
  have h := tensorSquare_preserves_symmetry k hx
  rwa [tensorSquare_cancel k g hk] at h

/-- Appendix A, lines 5008–5010 and 5020–5025. The first premise is the
    conclusion of conditioned_sup_symmetric_eq_top for the symmetric subgroup. -/
theorem relabelled_index_excludes_symmetric
    (S E : AddSubgroup (Fin 3 → Fin 3 → ZMod N))
    (full : S ⊔ symmetricTensors N = ⊤)
    (g k : Matrix (Fin 3) (Fin 3) (ZMod N)) (hg : g * k = 1)
    (large : 1 < (S.map (tensorSquareRelabel g) ⊔ E).index) :
    ¬ symmetricTensors N ≤ E := by
  intro included
  have top : S.map (tensorSquareRelabel g) ⊔ E = ⊤ := by
    apply top_unique
    intro x _
    have mem : tensorSquareRelabel k x ∈ S ⊔ symmetricTensors N := by
      rw [full]
      exact AddSubgroup.mem_top _
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp mem
    refine AddSubgroup.mem_sup.mpr ⟨tensorSquareRelabel g a, ⟨a, ha, rfl⟩,
      tensorSquareRelabel g b, included (tensorSquare_preserves_symmetry g hb), ?_⟩
    rw [← map_add, hab, tensorSquare_cancel g k hg]
  rw [top, AddSubgroup.index_top] at large
  exact (lt_irrefl 1) large

theorem conditioned_relabelled_index_excludes_symmetric [NeZero N] {m : ℕ}
    (S E : AddSubgroup (Fin 3 → Fin 3 → ZMod N)) [Fintype S]
    (h : Fin 3 → Fin 3 → ℂ) (symm : ∀ i j, h i j = h j i)
    (τ : ℂ)
    (L : Matrix (Fin 3 → Fin 3 → Fin N) (S × Fin m) ℂ)
    (left : L * (Matrix.of fun (r : S × Fin m) (f : Fin 3 → Fin 3 → Fin N) =>
      Complex.exp (τ * ((∑ i, ∑ j, ((f i j).val : ZMod N) * r.1.val i j).val : ℂ) / N) *
        (∑ i, ∑ j, ((f i j).val : ℂ) * h i j) ^ r.2.val / (r.2.val.factorial : ℂ)) = 1)
    (g k : Matrix (Fin 3) (Fin 3) (ZMod N)) (hg : g * k = 1)
    (large : 1 < (S.map (tensorSquareRelabel g) ⊔ E).index) :
    ¬ symmetricTensors N ≤ E := by
  apply relabelled_index_excludes_symmetric S E _ g k hg large
  refine conditioned_sup_symmetric_eq_top S (symmetricTensors N) ?_ ?_ h symm τ L left
  · intro i a b
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [Pi.single_apply, ha, hb]
  · intro i j a b
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp only [Pi.add_apply, Pi.single_apply, ite_apply, Pi.zero_apply,
        hai, haj, hbi, hbj, if_true, if_false, add_comm]

end Q484.JAppEarly
