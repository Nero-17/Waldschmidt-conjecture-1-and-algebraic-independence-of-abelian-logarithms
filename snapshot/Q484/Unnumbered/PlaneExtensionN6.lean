import Q484.Spectral.TargetKirszbraun

namespace Q484.Unnumbered
open Q484.Spectral Filter Topology
open scoped Classical
noncomputable section

variable {Y : Type} [MetricSpace Y]

def planeOnePoint (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (S : Type) [Fintype S] (x : S → ℝ × ℝ) (y : S → Y),
    (∀ i j, dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
    ∀ z, ∃ b : Y, ∀ i, dist (y i) b ≤ cartesianLength (x i) z

private theorem length_symm (x y : ℝ × ℝ) : cartesianLength x y = cartesianLength y x := by
  unfold cartesianLength
  congr 1
  ring

private theorem extendSequence (one : planeOnePoint Y)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ) (y : S → Y)
    (short : ∀ i j, dist (y i) (y j) ≤ cartesianLength (x i) (x j))
    (d : ℕ → ℝ × ℝ) :
    ∃ f : ℕ → Y, (∀ i n, dist (y i) (f n) ≤ cartesianLength (x i) (d n)) ∧
      ∀ n m, dist (f n) (f m) ≤ cartesianLength (d n) (d m) := by
  let Good (n : ℕ) (f : ℕ → Y) : Prop :=
    (∀ i k, k < n → dist (y i) (f k) ≤ cartesianLength (x i) (d k)) ∧
    ∀ k l, k < n → l < n → dist (f k) (f l) ≤ cartesianLength (d k) (d l)
  have step (n : ℕ) (f : {f // Good n f}) :
      ∃ g : {g // Good (n+1) g}, ∀ k, k < n → g.val k = f.val k := by
    obtain ⟨b,hb⟩ := one (S ⊕ Fin n) (Sum.elim x (fun i => d i.val))
      (Sum.elim y (fun i => f.val i.val)) (by
        rintro (i|i) (j|j)
        · exact short i j
        · exact f.property.1 i j j.isLt
        · rw [dist_comm, length_symm]
          exact f.property.1 j i i.isLt
        · exact f.property.2 i j i.isLt j.isLt) (d n)
    let g := fun k => if k = n then b else f.val k
    have hg (k) (hk : k < n) : g k = f.val k := by simp [g,hk.ne]
    have hb' (k) (hk : k < n) : dist (f.val k) b ≤ cartesianLength (d k) (d n) :=
      hb (.inr ⟨k,hk⟩)
    refine ⟨⟨g, ?_⟩, hg⟩
    constructor
    · intro i k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
      · rw [hg k h]
        exact f.property.1 i k h
      · simpa [g] using hb (.inl i)
    · intro k l hk hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h'|rfl
      · rw [hg k h, hg l h']
        exact f.property.2 k l h h'
      · simpa [g,h.ne] using hb' k h
      · rw [dist_comm,length_symm]
        simpa [g,h'.ne] using hb' l h'
      · simp [cartesianLength]
  obtain ⟨b,_⟩ := one S x y short (d 0)
  let F : (n : ℕ) → {f // Good n f} := Nat.rec
    (motive := fun n => {f // Good n f}) ⟨fun _ => b, by simp [Good]⟩
    (fun n f => (step n f).choose)
  have stable (k m : ℕ) (h : k+1 ≤ m) : (F m).val k = (F (k+1)).val k := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ((step m (F m)).choose_spec k hm).trans ih
  refine ⟨fun k => (F (k+1)).val k, fun i k => (F (k+1)).property.1 i k (by omega), ?_⟩
  intro k l
  dsimp only
  rw [← stable k (k+l+1) (by omega), ← stable l (k+l+1) (by omega)]
  exact (F (k+l+1)).property.2 k l (by omega) (by omega)

private theorem length_limit {ι : Type} {l : Filter ι} {u v : ι → ℝ × ℝ} {x y : ℝ × ℝ}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => cartesianLength (u i) (v i)) l (𝓝 (cartesianLength x y)) := by
  have h₁ : Tendsto (fun i => (u i).1) l (𝓝 x.1) := (continuous_fst.tendsto x).comp hu
  have h₂ : Tendsto (fun i => (u i).2) l (𝓝 x.2) := (continuous_snd.tendsto x).comp hu
  have h₃ : Tendsto (fun i => (v i).1) l (𝓝 y.1) := (continuous_fst.tendsto y).comp hv
  have h₄ : Tendsto (fun i => (v i).2) l (𝓝 y.2) := (continuous_snd.tendsto y).comp hv
  exact (((h₁.sub h₃).pow 2).add ((h₂.sub h₄).pow 2)).sqrt

theorem planeExtensionN6 (T : ImageTarget) [MetricSpace T.Y] [CompleteSpace T.Y]
    (metric : ∀ u v, T.dist u v = dist u v) (one : planeOnePoint T.Y) :
    T.kirszbraun := by
  intro S _ x y short
  simp only [metric] at short ⊢
  let d := TopologicalSpace.denseSeq (ℝ × ℝ)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨f,hf,hff⟩ := extendSequence one x y short d
  have approx (z : ℝ × ℝ) : ∃ a : ℕ → ℕ, Tendsto (fun n => d (a n)) atTop (𝓝 z) := by
    obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (hd z)
    choose a ha using hu
    refine ⟨a, ?_⟩
    simpa only [ha] using (show Tendsto (fun n => u n) atTop (𝓝 z) from lim)
  choose a ha using approx
  have lim (z : ℝ × ℝ) : ∃ b, Tendsto (fun n => f (a z n)) atTop (𝓝 b) := by
    apply cauchySeq_tendsto_of_complete
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have a1 : Tendsto (fun i : ℕ × ℕ => i.1) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hi => hi.1
    have a2 : Tendsto (fun i : ℕ × ℕ => i.2) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hi => hi.2
    have h := length_limit ((ha z).comp a1) ((ha z).comp a2)
    rw [show cartesianLength z z = 0 by simp [cartesianLength]] at h
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => hff (a z i.1) (a z i.2)) h
  choose p hp using lim
  refine ⟨p, funext fun i => ?_, fun u v => ?_⟩
  · change p (x i) = y i
    symm
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    have e := le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (hp (x i)))
      (length_limit tendsto_const_nhds (ha (x i))) (fun n => hf i (a (x i) n))
    simpa [cartesianLength] using e
  · exact le_of_tendsto_of_tendsto' ((hp u).dist (hp v)) (length_limit (ha u) (ha v))
      (fun n => hff (a u n) (a v n))

end
end Q484.Unnumbered

#print axioms Q484.Unnumbered.planeExtensionN6
