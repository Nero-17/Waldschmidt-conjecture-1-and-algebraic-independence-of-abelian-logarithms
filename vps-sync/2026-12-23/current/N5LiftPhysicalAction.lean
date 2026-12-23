import N5LiftBlockZero
namespace Q484.Tensor
open Q484.Compression Q484.Corners
noncomputable section
open scoped Classical
variable {R Shift I X Λ : Type} [Fintype R] [DecidableEq R] [Fintype X] [Fintype Λ]

def n5Replace (r : R) (i : N5Product X Λ R I) (v : I) : N5Product X Λ R I :=
  (i.1,i.2.1,Function.update i.2.2 r v)

theorem n5PhysicalAction [Fintype I] (r : R) (M : Matrix I I ℂ)
    (u : N5Product X Λ R I → ℂ) (i : N5Product X Λ R I) :
    (∑ v, M (i.2.2 r) v * u (n5Replace r i v)) = (n5Lift X Λ r M).mulVec u i := by
  classical
  have active (v : I) : (n5Replace r i v).2.2 r = v := by simp [n5Replace]
  have inj : Function.Injective (n5Replace r i) := by
    intro v w h
    exact (active v).symm.trans ((congrArg (fun j : N5Product X Λ R I => j.2.2 r) h).trans (active w))
  have fixed (v : I) : (n5Split r i).1 = (n5Split r (n5Replace r i v)).1 := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k
    exact (Function.update_of_ne k.property v i.2.2).symm
  let row := fun j => n5Lift X Λ r M i j * u j
  change _ = ∑ j, row j
  calc
    _ = ∑ j ∈ Finset.univ.image (n5Replace r i), row j := by
      rw [Finset.sum_image inj.injOn]
      apply Finset.sum_congr rfl
      intro v _
      simp only [row, n5Lift, Matrix.submatrix_apply, registerShift, Matrix.of_apply, if_pos (fixed v)]
      change M (i.2.2 r) v * u (n5Replace r i v) = M (i.2.2 r) ((n5Replace r i v).2.2 r) * u (n5Replace r i v)
      rw [active]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have ne : (n5Split r i).1 ≠ (n5Split r j).1 := by
        intro h
        apply hj
        refine Finset.mem_image.mpr ⟨j.2.2 r, Finset.mem_univ _, ?_⟩
        have hx := congrArg (fun z : X × Λ × ({l : R // l ≠ r} → I) => z.1) h
        have hl := congrArg (fun z : X × Λ × ({l : R // l ≠ r} → I) => z.2.1) h
        refine Prod.ext hx (Prod.ext hl ?_)
        funext k
        by_cases hk : k = r
        · subst k
          exact active _
        · change Function.update i.2.2 r (j.2.2 r) k = _
          rw [Function.update_of_ne hk]
          exact congrArg (fun z : X × Λ × ({l : R // l ≠ r} → I) => z.2.2 ⟨k,hk⟩) h
      simp only [row, n5Lift, Matrix.submatrix_apply, registerShift, Matrix.of_apply, if_neg ne, zero_mul]

theorem n5LiftPhysicalAction (X Λ W : Type) [Fintype X] [Fintype Λ] [Fintype W]
    [Fintype I] [DecidableEq W] [DecidableEq I]
    (σ : R → Shift → Equiv.Perm I) (c : R → Shift → ℂ) :
    let cell := fun r (i : N5Product X Λ R (W × I)) => (i.2.2 r).1
    let lift := fun r a => n5Lift X Λ r (insideMatrix W (σ r a) (c r a))
    (∀ r a (u : N5Product X Λ R (W × I) → ℂ) (i : N5Product X Λ R (W × I)),
      (∑ v, insideMatrix W (σ r a) (c r a) (i.2.2 r) v * u (n5Replace r i v)) =
        (lift r a).mulVec u i) ∧
    (∀ r a i j, cell r i ≠ cell r j → lift r a i j = 0) ∧
    (∀ r a k, k ≠ r → ∀ i j, cell k i ≠ cell k j → lift r a i j = 0) := by
  exact ⟨fun r a u i => n5PhysicalAction r _ u i, n5InsideBlockZero X Λ W σ c⟩
end
end Q484.Tensor
