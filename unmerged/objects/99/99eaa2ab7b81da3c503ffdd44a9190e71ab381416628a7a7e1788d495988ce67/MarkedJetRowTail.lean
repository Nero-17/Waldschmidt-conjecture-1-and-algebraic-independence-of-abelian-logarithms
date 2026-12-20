import Q484.HeightFull.MarkedJetTotalTail
namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1600000
theorem markedJetRowTail {I J F T W U Y : Type} [Field F]
    {K : W → Type} [∀ v, NormedField (K v)] [∀ v, CompleteSpace (K v)]
    [∀ v, IsUltrametricDist (K v)] {d J₀ D : ℕ}
    (S : U → Y → (Fin d → ℕ) → MarkSeries I J F T) (c : I → F)
    (σ : ∀ v, F →+* K v) (x : ∀ v, MarkParam I J → K v)
    (a : U → Y → (Fin d → ℕ) → F) (shift : W → Equiv.Perm Y)
    (except : W → U → Finset Y)
    {gain m P : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hm : m ≤ P)
    (R : W → MarkParam I J → ℝ) (pos : ∀ v j, 0 ≤ R v j)
    (hx : ∀ v j, ‖x v (.inl j)‖ ≤ R v (.inl j) * (2 : ℝ)^(-gain))
    (hc : ∀ v i, ‖σ v (c i)‖ ≤ R v (.inr i) * (2 : ℝ)^(-gain))
    (hj : ∀ v u y, y ∉ except v u → ∀ k, (∑ i,k i) ≤ J₀ →
      let A := S u (shift v y) k
      (∀ n, ∀ b ∈ A.terms n, ‖eval₂Hom (σ v) (x v) (A.jet n b)‖ *
        ∏ j, R v (A.index n b j) ≤ (2 : ℝ)^m) ∧
      HasSum (fun n => eval₂Hom (σ v) (x v) (A.layer c n)) (σ v (a u y k)))
    (hd : ∀ u y k, (∑ i,k i) ≤ J₀ → ∀ n ≤ seriesCutOrder gain P,
      ∀ b ∈ (S u y k).terms n, ((S u y k).jet n b).totalDegree ≤ D) :
    let poly := fun u y k => jetCut ((S u y k).layer c) (seriesCutOrder gain P)
    (∀ v u y, y ∉ except v u → ∀ k, (∑ i,k i) ≤ J₀ →
      ‖σ v (a u y k) - eval (x v) (MvPolynomial.map (σ v) (poly u (shift v y) k))‖ ≤ (2:ℝ)^(-40*P)) ∧
    (∀ v u y, y ∉ except v u → ∀ k, (∑ i,k i) ≤ J₀ → ‖σ v (a u y k)‖ ≤ (2:ℝ)^m) ∧
    ∀ u y k, (∑ i,k i) ≤ J₀ → (poly u y k).totalDegree ≤ seriesCutOrder gain P + D := by
  intro poly
  have both v u y (hy : y ∉ except v u) k (hk : (∑ i,k i) ≤ J₀) :=
    (S u (shift v y) k).markedJetTotalTail c (σ v) (x v) (a u y k) hg hp hm (R v)
      (pos v) (hx v) (hc v) (hj v u y hy k hk).1 (hj v u y hy k hk).2
  refine ⟨?_,fun v u y hy k hk => (both v u y hy k hk).2,
    fun u y k hk => (S u y k).trunc_degree c _ D (hd u y k hk)⟩
  intro v u y hy k hk
  rw [← eval₂_eq_eval_map]
  exact (both v u y hy k hk).1
#print axioms markedJetRowTail
end Q484.HeightGrid
