import Q484.HeightFull.Rank61SingleCoeffs
import Q484.HeightFull.ChosenGridDirection

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth MvPolynomial Matrix
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem rank61SingleDirection {d : ℕ} (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) {F : Type} [Field F] [CharZero F]
    (φ : MvPolynomial (MarkParam I J) F →+* ℂ)
    (M : Matrix (Col I J) (Col I J) ℂ)
    (h : ∀ i j, singleMatrix M i (collapseCol j) =
      ∑ b : Col I J, if collapseCol b = i then M b j else 0)
    (u : Fin (2*r) → Fin d) :
    globalFullTransform (fun _ : Fin (2*r) => ((singleMatrix M).submatrix e e)ᵀ)
      (fun w => φ (rank61SingleCoeffs row col r f a F (e ∘ w))) u =
      ∑ v : Word I J r with collapseCol ∘ v = e ∘ u,
        tensorAction (2*r) M (fun w => φ (coefficients row col r f a F w)) v := by
  have eq := congrFun (globalFullTransform_tensor e (singleMatrix M)
    (fun w : Fin (2*r) → SingleCol I J => φ (rank61SingleCoeffs row col r f a F w))) u
  refine eq.trans ?_
  change (∑ w : Fin (2*r) → SingleCol I J,
      (∏ t, singleMatrix M (e (u t)) (w t)) * φ (rank61SingleCoeffs row col r f a F w)) =
    ∑ v : Word I J r with collapseCol ∘ v = e ∘ u,
      ∑ w : Word I J r, (∏ t, M (v t) (w t)) * φ (coefficients row col r f a F w)
  rw [Finset.sum_comm (s := Finset.univ.filter (fun v : Word I J r => collapseCol ∘ v = e ∘ u))]
  have hp := rank61SinglePair row col r f a φ
    (fun w => ∏ t, singleMatrix M (e (u t)) (w t))
  simp only [mul_comm (φ _) _] at hp
  refine hp.trans ?_
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_mul]
  apply congrArg (fun z : ℂ => z * φ (coefficients row col r f a F w))
  change (∏ t, singleMatrix M (e (u t)) (collapseCol (w t))) = _
  simp only [h]
  rw [Fintype.prod_sum (κ := fun _ : Fin (2*r) => Col I J)
    (fun t b => if collapseCol b = e (u t) then M b (w t) else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : collapseCol ∘ v = e ∘ u
  · rw [if_pos hv]
    exact Finset.prod_congr rfl fun t _ => if_pos (congrFun hv t)
  · rw [if_neg hv]
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hv
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem rank61SingleSelect {d k : ℕ} (e : Fin d ≃ SingleCol I J)
    (M : Matrix (Col I J) (Col I J) ℂ)
    (h : ∀ i j, M (selectCol i) j =
      if selectCol (collapseCol j) = j then singleMatrix M i (collapseCol j) else 0)
    (c : (Fin k → Col I J) → ℂ) (u : Fin k → Fin d) :
    globalFullTransform (fun _ : Fin k => ((singleMatrix M).submatrix e e)ᵀ)
      (fun w => c (selectCol ∘ e ∘ w)) u =
      tensorAction k M c (selectCol ∘ e ∘ u) := by
  have eq := congrFun (globalFullTransform_tensor e (singleMatrix M)
    (fun w : Fin k → SingleCol I J => c (selectCol ∘ w))) u
  refine eq.trans ?_
  let lift := fun w : Fin k → SingleCol I J => selectCol ∘ w
  have inj : Function.Injective lift := by
    intro x y he
    funext t
    simpa only [lift, Function.comp_apply, collapse_select] using
      congrArg collapseCol (congrFun he t)
  let term := fun v : Fin k → Col I J => (∏ t, M (selectCol (e (u t))) (v t)) * c v
  change (∑ w : Fin k → SingleCol I J,
      (∏ t, singleMatrix M (e (u t)) (w t)) * c (selectCol ∘ w)) = ∑ v, term v
  trans ∑ v ∈ Finset.univ.image lift, term v
  · rw [Finset.sum_image inj.injOn]
    apply Finset.sum_congr rfl
    intro w _
    simp only [term,lift,Function.comp_apply,h,collapse_select,ite_true]
  · refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro v _ hv
    have ne : selectCol ∘ (collapseCol ∘ v) ≠ v := by
      intro he
      exact hv (Finset.mem_image.mpr ⟨collapseCol ∘ v, Finset.mem_univ _, he⟩)
    obtain ⟨t,ht⟩ := Function.ne_iff.mp ne
    unfold term
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    change selectCol (collapseCol (v t)) ≠ v t at ht
    rw [h, if_neg ht]

#print axioms rank61SingleSelect
#print axioms rank61SingleDirection
end Q484.HeightGrid
