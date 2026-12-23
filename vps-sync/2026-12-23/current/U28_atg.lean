import U28ActualBoundary
namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Real
open scoped Classical
noncomputable section

def u28ExtendedCost (T : ImageTarget) {S : Type} [Fintype S] (x : S → T.Y)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) : WithBot ℝ :=
  if V = 0 then ⊥ else ↑(T.cost S x D V)

theorem u28_atg_cases {T : ImageTarget} (h : T ∈ completeOrdinaryTargetsN6)
    {S : Type} [Fintype S] (x : S → T.Y) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) :
    u28ExtendedCost T x D 0 = ⊥ ∧
    (∀ y, V ≠ 0 → u28ExtendedCost T (fun _ : S => y) D V = ↑(0 : ℝ)) ∧
    (∀ i j, x i = x j → T.dist (x i) (x j) = 0) := by
  refine ⟨by simp [u28ExtendedCost], ?_, ?_⟩
  · intro y hv
    rw [u28ExtendedCost, if_neg hv, h.1.collapse S y D V hv]
  · intro i j he
    rw [he, h.1.self]

theorem u28_atg_positive {T : ImageTarget} (h : T ∈ completeOrdinaryTargetsN6)
    {r : ℕ} [Nontrivial (Fin r)] (x : Fin r → T.Y) (i j : Fin r)
    (hd : 0 < T.dist (x i) (x j)) :
    ∃ (Q : OrdinarySystem (Fin r)) (t : ℝ), 0 < t ∧
      ∀ (D : Fin r → Type) [∀ k, Fintype (D k)] (V : (∀ k, D k) → ℂ), V ≠ 0 →
        u28ExtendedCost T x D V = ↑(t * (log (Q.value D V) / log 2)) := by
  have hij : i ≠ j := by
    intro he
    rw [he,h.1.self] at hd
    exact lt_irrefl _ hd
  obtain ⟨Q,t,ht,hn,_⟩ := h.1.normal (Fin r) x
  have hw := h.1.wire x i j hij
  refine ⟨Q,t,ht.lt_of_ne ?_,?_⟩
  · intro he
    have hz : t = 0 := he.symm
    have aux (D : Fin r → Type) [∀ k, Fintype (D k)] (V : (∀ k, D k) → ℂ) :
        T.cost (Fin r) x D V = 0 := by
      by_cases hv : V = 0
      · rw [hv,h.1.zero]
      · rw [hn D V hv,hz,zero_mul]
    rw [aux] at hw
    exact (ne_of_lt hd) hw
  · intro D inst V hv
    rw [u28ExtendedCost,if_neg hv,hn D V hv]
end
end Q484.Unnumbered20
