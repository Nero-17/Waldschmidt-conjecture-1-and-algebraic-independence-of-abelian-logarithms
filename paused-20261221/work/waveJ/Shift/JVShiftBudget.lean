import JTShiftCollected
import JTShiftCollected2
namespace Q484.JVShiftBudget

theorem collisionBudget (draws : ℕ) (G : ℝ) (n : ℕ)
    (h : 2 * (draws : ℝ)^2 < G^(n+1)) :
    ((draws : ℝ) * ((draws : ℝ) - 1) / 2) / G^(n+1) < 1 / 4 := by
  have hp : 0 < G^(n+1) := lt_of_le_of_lt (by positivity) h
  rw [div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)]
  linarith [Nat.cast_nonneg (α := ℝ) draws]

theorem collisionBudgetDownstream (draws : ℕ) (G : ℝ) (n : ℕ) (p : ℝ)
    (h : 2 * (draws : ℝ)^2 < G^(n+1))
    (hp : p ≤ ((draws : ℝ) * ((draws : ℝ) - 1) / 2) / G^(n+1)) :
    p < 1 / 4 := hp.trans_lt (collisionBudget draws G n h)

theorem jtArchCost (m k : ℕ) (A N : ℝ) :
    (m : ℝ) * (A / N ^ 2) ^ k = (m : ℝ) * A ^ k / N ^ (2 * k) := by
  rw [div_pow, ← pow_mul, mul_div_assoc]

theorem jtArchQuarter (P G k m : ℕ) (A N : ℝ)
    (h : (P : ℝ) / G ≤ A / N ^ 2)
    (hb : (m : ℝ) * A ^ k / N ^ (2 * k) < 1 / 4) :
    (m : ℝ) * ((P : ℝ) ^ k / (G : ℝ) ^ k) < 1 / 4 := by
  apply Q484.JTShiftCollected.archBudget P G k m (A / N ^ 2) (1 / 4) h
  rw [jtArchCost]
  exact hb

theorem jtArchQuarterOfCross (P G k m : ℕ) (A N : ℝ)
    (hn : 0 < N) (h : (P : ℝ) / G ≤ A / N ^ 2)
    (hb : 4 * ((m : ℝ) * A ^ k) < N ^ (2 * k)) :
    (m : ℝ) * ((P : ℝ) ^ k / (G : ℝ) ^ k) < 1 / 4 := by
  apply jtArchQuarter P G k m A N h
  rw [div_lt_div_iff₀ (by positivity : 0 < N ^ (2 * k)) (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem test_rows_embedding {α ι : Type*} [DecidableEq α]
    (sample : Finset α) (tests : Finset ι) (bad : ι → Finset α)
    (L b g : ℕ) (hL : sample.card = L) (hg : g + b < L)
    (hb : ∀ i ∈ tests, (sample ∩ bad i).card ≤ b) :
    ∀ i ∈ tests, g < (sample \ bad i).card ∧
      Nonempty (Fin (g + 1) ↪ ↥(sample \ bad i)) := by
  intro i hi
  have hp := Finset.card_sdiff_add_card_inter sample (bad i)
  have hbad := hb i hi
  have hgood : g < (sample \ bad i).card := by omega
  refine ⟨hgood, ?_⟩
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    (show g + 1 ≤ (sample \ bad i).card from hgood)

theorem dispatchTests {Row Test : Type*} [DecidableEq Row]
    {draws : ℕ} (x : Fin draws → Row) (hx : Function.Injective x)
    (bad : Test → Finset Row) (limit : Test → ℕ) :
    let rows := Finset.univ.map (⟨x, hx⟩ : Fin draws ↪ Row)
    (∀ t, (Finset.univ.filter (fun i => x i ∈ bad t)).card =
      (rows ∩ bad t).card) ∧
    ((∀ t, (Finset.univ.filter (fun i => x i ∈ bad t)).card ≤ limit t) ↔
      ∀ t, (rows ∩ bad t).card ≤ limit t) := by
  intro rows
  have count (t : Test) :
      (Finset.univ.filter (fun i => x i ∈ bad t)).card =
        (rows ∩ bad t).card := by
    have h : rows.filter (fun r => r ∈ bad t) = rows ∩ bad t := by
      ext r
      simp
    rw [← h]
    exact (Q484.JTShiftDispatch.dispatch x hx (fun r => r ∈ bad t)).2.2.symm
  refine ⟨count, ?_⟩
  simp only [count]
end Q484.JVShiftBudget
