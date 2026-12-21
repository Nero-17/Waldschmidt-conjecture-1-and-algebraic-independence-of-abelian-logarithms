import Mathlib
open Filter Topology
namespace Q484.PackSeven

theorem n7_extract (P : ℕ → Prop) (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) := by
  choose step hs hp using h
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ x => step (x + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    change φ n < step (φ n + 1)
    exact hs (φ n + 1)
  · intro n
    cases n with
    | zero => exact hp 0
    | succ n => exact hp (φ n + 1)

theorem n7_chart_subsequence {I : Type*} [Fintype I]
    (chart : I → ℕ → Prop) (hcover : ∀ n, ∃ i, chart i n) :
    ∃ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, chart i (φ n) := by
  classical
  have hi : ∃ i, ∀ N : ℕ, ∃ n, N ≤ n ∧ chart i n := by
    by_contra! h
    choose N hN using h
    let m := Finset.univ.sup N
    obtain ⟨i,hi⟩ := hcover m
    have hle : N i ≤ m := Finset.le_sup (f := N) (Finset.mem_univ i)
    exact hN i m hle hi
  obtain ⟨i,hi⟩ := hi
  exact ⟨i,n7_extract (chart i) hi⟩

theorem n7_eventually_of_charts {I : Type*} [Fintype I]
    (chart : I → ℕ → Prop) (hcover : ∀ n, ∃ i, chart i n)
    (P : ℕ → Prop)
    (hsub : ∀ i, ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ n, chart i (φ n)) → ∀ᶠ n in atTop, P (φ n)) :
    ∀ᶠ n in atTop, P n := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  obtain ⟨ψ,hψ,hfail⟩ := n7_extract (fun n => ¬ P n) h
  obtain ⟨i,φ,hφ,hc⟩ := n7_chart_subsequence
    (fun i n => chart i (ψ n)) (fun n => hcover (ψ n))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsub i (ψ ∘ φ) (hψ.comp hφ) hc)
  exact hfail (φ N) (hN N le_rfl)

theorem n7_glue_distance {I : Type*} [Fintype I] (chart : I → ℕ → Prop)
    (hcover : ∀ n, ∃ i, chart i n) (d : ℕ → ℝ) (localD : I → ℕ → ℝ)
    (heq : ∀ i n, chart i n → d n = localD i n)
    (hd : Tendsto d atTop (𝓝 0)) (P : ℕ → Prop)
    (hlocal : ∀ i, ∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, chart i (φ n)) →
      Tendsto (localD i ∘ φ) atTop (𝓝 0) → ∀ᶠ n in atTop, P (φ n)) :
    ∀ᶠ n in atTop, P n := by
  apply n7_eventually_of_charts chart hcover P
  intro i φ hφ hc
  apply hlocal i φ hφ hc
  exact (hd.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => heq i _ (hc n))

end Q484.PackSeven
