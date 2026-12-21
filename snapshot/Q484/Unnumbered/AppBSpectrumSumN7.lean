import Q484.Unnumbered.AppBPriceFirstN6

namespace Q484.Unnumbered
open Real
open scoped Classical

theorem selectorCardN7 (m : ℕ) :
    Fintype.card (Σ k : Fin (m+1), Fin k.val → Bool) < 2^(m+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  suffices h : ∀ n : ℕ, (∑ k : Fin n, 2^k.val : ℕ) + 1 = 2^n by
    exact Nat.lt_of_succ_le (h (m+1)).le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem appBSpectrumSumN7 {m lam E : ℕ} {δ Δ : ℝ}
    {α : Type*} [Fintype α]
    (code : α ↪ (Σ k : Fin (m+1), Fin k.val → Bool) × (Fin lam → Bool))
    (A : α → Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (C : Matrix (Fin (2^E)) (Fin (2^E)) ℝ) (hs : C = ∑ a, A a)
    (price : ∀ q : RealSpectrumN6, C ≠ 0 →
      2 * (log (q.value C) / log 2) ≤
        2 * (E : ℝ) - δ * E + Δ * Real.logb 2 (Fintype.card α)) :
    C ≠ 0 → ∃ terms : ℕ, 0 < terms ∧ terms < 2^(m+1+lam) ∧
      sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E : ℝ) - δ * E + Δ * Real.logb 2 terms := by
  intro hn
  have ha : Nonempty α := by
    by_contra he
    letI : IsEmpty α := not_nonempty_iff.mp he
    exact hn (by simpa using hs)
  refine ⟨Fintype.card α, Fintype.card_pos, ?_, ?_⟩
  · refine lt_of_le_of_lt (Fintype.card_le_of_injective code code.injective) ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (selectorCardN7 m) (by positivity)
  · apply csSup_le ⟨_,Set.mem_range_self rankSpectrumN6⟩
    rintro _ ⟨q,rfl⟩
    exact price q hn

noncomputable def acceptedSelectorCodeN7 {m lam : ℕ}
    (accepted : (Σ k : Fin (m+1), Fin k.val → Bool) → Prop)
    (width : {d // accepted d} → ℕ) (hw : ∀ d, width d ≤ lam) :
    (Σ d : {d // accepted d}, Fin (width d) → Bool) ↪
      (Σ k : Fin (m+1), Fin k.val → Bool) × (Fin lam → Bool) where
  toFun z := (z.1.val, fun i => if h : i.val < width z.1 then z.2 ⟨i.val,h⟩ else false)
  inj' := by
    rintro ⟨d,w⟩ ⟨d',w'⟩ h
    have hd : d = d' := Subtype.ext (congrArg Prod.fst h)
    subst d'
    have he : w = w' := by
      funext i
      have eq := congrFun (congrArg Prod.snd h) (⟨i.val, lt_of_lt_of_le i.isLt (hw d)⟩ : Fin lam)
      simpa [i.isLt] using eq
    subst w'
    rfl

#print axioms acceptedSelectorCodeN7
#print axioms selectorCardN7
#print axioms appBSpectrumSumN7
end Q484.Unnumbered
