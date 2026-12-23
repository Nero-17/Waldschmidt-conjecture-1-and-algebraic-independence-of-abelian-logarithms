import JActualAppChainExpense
import Q484.Tensor.ProbeNormalSelector
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000

theorem placedSelector081 {I S : Type} [Fintype I] [Fintype S] [Nonempty I] [Nonempty S]
    (Q : OrdinarySystem S) (p : I → S) :
    Q.placed p (fun i => i ∈ (Set.univ : Set I) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ∈ Set.Icc (1 : ℝ) 2 := by
  classical
  let D := fun i : I => i ∈ (Set.univ : Set I) → ZMod 2
  let T := incidenceTensor p D (fullDiagonal Set.univ (ZMod 2))
  have nz : T ≠ 0 := by
    intro h
    apply fullDiagonal_ne_zero (Set.univ : Set I) (ZMod 2)
    funext x
    have hh := congrFun h (incidenceEquiv p D x)
    simpa [T,incidenceTensor] using hh
  refine ⟨ordinary_one_le _ nz (Q.value (incidenceBasis p D)) (Q.value (fun _ => Unit))
    (Q.mono _ _) Q.unit, ?_⟩
  let B := fun j : S => j ∈ (Set.univ : Set S) → ZMod 2
  let M : ∀ j, Matrix (incidenceBasis p D j) (B j) ℂ :=
    fun j x y => if ∀ k, x k (Set.mem_univ _) = y (Set.mem_univ j) then 1 else 0
  have eq : contractSites M (fullDiagonal Set.univ (ZMod 2)) = T := by
    funext x
    let z := (incidenceEquiv p D).symm x
    let c := fun a : ZMod 2 => fun (j : S) (_ : j ∈ (Set.univ : Set S)) => a
    have good (a : ZMod 2) (ha : ∀ i (h : i ∈ (Set.univ : Set I)), z i h = a) :
        (∏ j, M j (x j) (c a j)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      refine if_pos ?_
      rintro ⟨i,rfl⟩
      exact ha i (Set.mem_univ _)
    have support (y : ∀ j, B j)
        (hy : (∏ j, M j (x j) (y j)) * fullDiagonal Set.univ (ZMod 2) y ≠ 0) :
        ∃ a, y = c a ∧ ∀ i (h : i ∈ (Set.univ : Set I)), z i h = a := by
      have diag := right_ne_zero_of_mul hy
      unfold fullDiagonal at diag
      split at diag
      · rename_i h
        obtain ⟨a,ha⟩ := h
        refine ⟨a,funext (fun j => funext (ha j)),?_⟩
        intro i hi
        have hh : M (p i) (x (p i)) (y (p i)) ≠ 0 := by
          intro he
          exact (left_ne_zero_of_mul hy) (Finset.prod_eq_zero (Finset.mem_univ (p i)) he)
        unfold M at hh
        split at hh
        · rename_i ht
          exact (ht ⟨i,rfl⟩).trans (ha (p i) (Set.mem_univ _))
        · exact (hh rfl).elim
      · exact (diag rfl).elim
    unfold contractSites
    change _ = fullDiagonal (Set.univ : Set I) (ZMod 2) z
    by_cases h : ∃ a : ZMod 2, ∀ i (hi : i ∈ (Set.univ : Set I)), z i hi = a
    · rw [show fullDiagonal (Set.univ : Set I) (ZMod 2) z = 1 from if_pos h]
      obtain ⟨a,ha⟩ := h
      rw [Finset.sum_eq_single (c a)]
      · rw [good a ha,one_mul]
        exact if_pos ⟨a,fun _ _ => rfl⟩
      · intro y _ hy
        by_contra hh
        obtain ⟨b,he,hb⟩ := support y hh
        obtain ⟨i⟩ := ‹Nonempty I›
        exact hy (he.trans (congrArg c ((hb i (Set.mem_univ _)).symm.trans (ha i (Set.mem_univ _)))))
      · simp
    · rw [show fullDiagonal (Set.univ : Set I) (ZMod 2) z = 0 from if_neg h]
      apply Finset.sum_eq_zero
      intro y _
      by_contra hh
      obtain ⟨a,_,ha⟩ := support y hh
      exact h ⟨a,ha⟩
  have hh := Q.mono (incidenceBasis p D) B M (fullDiagonal Set.univ (ZMod 2))
  rw [eq] at hh
  refine hh.trans ?_
  unfold B
  rw [probe_univ_diagonal_value,ZMod.card]
  norm_num

theorem recovery081_chain {s d t : ℕ} (f : ProbeImage) (y : ExtendedSites s → ℝ × ℝ)
    (Q : OrdinarySystem (ExtendedSites s)) (a : ℝ) (hn : ProbeNormal f.cost y Q a)
    (V : SiteTensor s d t) (hv : V ≠ 0) :
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) V =
      a * (log (Q.value (extendedBasis s d t) (extendTensor V)) / log 2) ∧
    f.cost (ChainSites s) (fun i => y (.inl i))
      (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ a := by
  refine ⟨actualChainPlaced29 f y Q a hn V hv,?_⟩
  rw [hn.placed (Sum.inl : ChainSites s → ExtendedSites s) _ _ (fullDiagonal_ne_zero _ _)]
  have h := placedSelector081 Q (Sum.inl : ChainSites s → ExtendedSites s)
  exact mul_le_of_le_one_right hn.nonneg ((div_le_one (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    (log_le_log (lt_of_lt_of_le zero_lt_one h.1) h.2))
end Q484.Spectral
