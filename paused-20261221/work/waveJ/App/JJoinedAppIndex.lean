import JActualAppIndex

namespace Q484.Tensor
open Module Q484.Stopping Filter

theorem fullRankIndexLimit {ι : Type*} {l : Filter ι}
    {E G : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] {κ : Type*} [Fintype κ] (hκ : Fintype.card κ = 9)
    (n m : ι → ℕ) (b : ∀ i, Basis (Fin (n i)) ℤ (E i))
    (T : ∀ i, AddSubgroup (E i)) (t : ∀ i, Basis (Fin (n i)) ℤ (T i))
    (x : ∀ i, E i →ₗ[ℤ] (κ → ℤ))
    (hi : ∀ i, LinearIndependent ℂ (fun j => integralForm ℂ (x i (t i j))))
    (f : ∀ i, E i →+ G i) (S : ∀ i, AddSubgroup (G i))
    (hm : ∀ i, (S i).index = m i)
    (B : ι → ℝ) (hB : ∀ i, 0 < B i)
    (h : ∀ i j k, |(x i (t i j) k : ℝ)| ≤ B i)
    (hdiv : Tendsto (fun i => ((S i ⊔ (T i).map (f i)).index : ℝ) / B i ^ n i)
      l atTop) :
    (∀ᶠ i in l, 1 < (S i ⊔ (f i).range).index ∧
      (S i ⊔ (f i).range).index ≤ (S i ⊔ (T i).map (f i)).index ∧
      (S i ⊔ (T i).map (f i)).index ≤ m i) ∧
    ¬ (∃ᶠ i in l, (S i ⊔ (f i).range).index = 1) := by
  have hchain : ∀ᶠ i in l, 1 < (S i ⊔ (f i).range).index ∧
      (S i ⊔ (f i).range).index ≤ (S i ⊔ (T i).map (f i)).index ∧
      (S i ⊔ (T i).map (f i)).index ≤ m i := by
    filter_upwards [hdiv.eventually (eventually_gt_atTop ((3:ℝ)^9))] with i hlarge
    obtain ⟨ha,hb,hc⟩ := fullRankIndexBranches hκ (b i) (T i) (t i) (x i)
      (hi i) (f i) (S i) (B i) (hB i) (h i) hlarge
    exact ⟨ha,hb,hc.trans_eq (hm i)⟩
  refine ⟨hchain, ?_⟩
  intro hone
  obtain ⟨i,heq,hs,_⟩ := (hone.and_eventually hchain).exists
  exact hs.ne heq.symm

end Q484.Tensor
