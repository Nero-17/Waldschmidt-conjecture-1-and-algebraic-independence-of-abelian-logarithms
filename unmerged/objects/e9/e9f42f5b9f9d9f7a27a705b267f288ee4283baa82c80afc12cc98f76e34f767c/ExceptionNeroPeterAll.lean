import Q484.Crystal.ExceptionNeroPeterTop

namespace Q484.Crystal

variable {K : Type} [Field K]

theorem exceptionNeroPeterCoefficients {n : ℕ} (nodes : Fin (n+1) ↪ K)
    (hb : ∀ d : ℕ, d ≤ n → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0)
    (c : ∀ d : ℕ, Fin (d+1) → Fin (d+1) → K)
    (h : ∀ M : Matrix (Fin 2) (Fin 2) K, M.det = 1 →
      ∑ d : Fin (n+1), ∑ i : Fin (d.val+1), ∑ j : Fin (d.val+1),
        fourPeterEntry M d.val i.val j.val * c d.val i j = 0) :
    ∀ d : ℕ, d ≤ n → ∀ i j, c d i j = 0 := by
  induction n with
  | zero =>
    intro d hd
    have he : d = 0 := Nat.eq_zero_of_le_zero hd
    subst d
    exact exceptionNeroPeterTop nodes (hb 0 le_rfl) c h
  | succ n ih =>
    have top := exceptionNeroPeterTop nodes (hb (n+1) le_rfl) c h
    intro d hd
    rcases Nat.eq_or_lt_of_le hd with he | hl
    · subst d
      exact top
    · let e : Fin (n+1) ↪ K :=
        ⟨fun i => nodes i.castSucc, fun i j hij => Fin.ext (congrArg (@Fin.val (n+2)) (nodes.injective hij))⟩
      refine ih e (fun m hm => hb m (hm.trans (Nat.le_succ n))) ?_ d (Nat.le_of_lt_succ hl)
      intro M hM
      have hz := h M hM
      rw [Fin.sum_univ_castSucc] at hz
      simpa only [Fin.val_last, Fin.val_castSucc, top, mul_zero, Finset.sum_const_zero,
        add_zero] using hz

theorem exceptionNeroPeterAll {n : ℕ} (nodes : Fin (n+1) ↪ K)
    (hb : ∀ d : ℕ, d ≤ n → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0) :
    LinearIndependent K
      (fun a : Σ d : Fin (n+1), Fin (d.val+1) × Fin (d.val+1) =>
        fun M : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} =>
          fourPeterEntry M.val a.1.val a.2.1.val a.2.2.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro r hr a
  let c : ∀ d : ℕ, Fin (d+1) → Fin (d+1) → K :=
    fun d i j => if hd : d < n+1 then r ⟨⟨d,hd⟩,i,j⟩ else 0
  have hc (d : Fin (n+1)) (i j : Fin (d.val+1)) : c d.val i j = r ⟨d,i,j⟩ := by
    simp only [c, dif_pos d.isLt, Fin.eta]
  obtain ⟨d,i,j⟩ := a
  rw [← hc d i j]
  refine exceptionNeroPeterCoefficients nodes hb c ?_ d.val (Nat.le_of_lt_succ d.isLt) i j
  intro M hM
  have hz := congrFun hr ⟨M,hM⟩
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at hz
  simpa only [hc, mul_comm] using hz

#print axioms exceptionNeroPeterAll
end Q484.Crystal

