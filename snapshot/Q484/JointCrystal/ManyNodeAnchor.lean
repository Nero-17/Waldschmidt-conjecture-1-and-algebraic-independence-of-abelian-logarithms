import Q484.JointCrystal.ManyNodeGrid
import Q484.CrystalFull.ManyIdeal

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {σ : Type}

private def manyNodeVars (σ : Type) :
    Empty ⊕ Slots σ → MvPolynomial (σ × Fin 5) ℚ :=
  let U := fun s : σ => fun i : Fin 5 =>
    !![(1 : MvPolynomial (σ × Fin 5) ℚ), X (s,i); 0, 1]
  let L := fun s : σ => fun i : Fin 5 =>
    !![(1 : MvPolynomial (σ × Fin 5) ℚ), 0; X (s,i), 1]
  let B := fun s => U s 0 * L s 1 * U s 2 * L s 3 * U s 4
  Sum.elim Empty.elim (fun t => B t.1 t.2.1 t.2.2)

private theorem manyNodeVars_eval (x : σ × Fin 5 → ℂ)
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    aeval x (aeval (manyNodeVars σ) p) = aeval (manyEntries Empty.elim
      (fun s => fiveShears (fun j => x (s,j)))) p := by
  have h : (aeval x : MvPolynomial (σ × Fin 5) ℚ →ₐ[ℚ] ℂ).comp
      (aeval (manyNodeVars σ)) = aeval (manyEntries Empty.elim
      (fun s => fiveShears (fun j => x (s,j)))) := by
    ext i
    rcases i with i | ⟨s,i,j⟩
    · exact i.elim
    · fin_cases i <;> fin_cases j <;> simp [manyNodeVars,manyEntries,fiveShears,
        upperShear,lowerShear,Matrix.mul_apply,Fin.sum_univ_two]
  exact DFunLike.congr_fun h p

theorem manyAnchorValue_exists (p : MvPolynomial (Empty ⊕ Slots σ) ℚ)
    (B : σ → Frame ℂ) (hd : ∀ s, (B s).det = 1)
    (hp : aeval (manyEntries Empty.elim B) p ≠ 0) :
    ∃ a : σ → Fin 5 → ℕ, manyAnchorValue p a ≠ 0 := by
  classical
  by_contra! hz
  have he : (aeval (manyNodeVars σ) p).map (algebraMap ℚ ℂ) = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    choose a ha using fun i => hx i (Set.mem_univ _)
    rw [map_zero,eval_map]
    change aeval x (aeval (manyNodeVars σ) p) = 0
    rw [manyNodeVars_eval,← show (fun i => (a i : ℂ)) = x from funext ha]
    exact hz (fun s t => a (s,t))
  choose z h using fun s => fiveShears_surj (B s) (hd s)
  apply hp
  have h0 := congrArg (eval (fun i : σ × Fin 5 => z i.1 i.2)) he
  rw [eval_map,map_zero] at h0
  change aeval (fun i : σ × Fin 5 => z i.1 i.2) (aeval (manyNodeVars σ) p) = 0 at h0
  rw [manyNodeVars_eval] at h0
  change aeval (manyEntries Empty.elim (fun s => fiveShears (z s))) p = 0 at h0
  rwa [funext h] at h0

end
end Q484.JointCrystal
