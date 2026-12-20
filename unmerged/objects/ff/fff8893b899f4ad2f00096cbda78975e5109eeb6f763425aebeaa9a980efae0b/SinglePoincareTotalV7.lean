import Q484.SignedFull.TotalSamplingJointV7
import Q484.SignedFull.SinglePoincareJointV7
import Q484.SignedFull.SingleJointPowerV7
import Q484.SignedFull.SinglePullStop28
import Q484.SignedFull.ScaledSampling

namespace Q484.Height
open Filter Q484.Main Q484.Signed Q484.Scales Q484.Crystal Q484.Stopping Q484.Readout
open scoped Classical

set_option maxHeartbeats 3500000 in
theorem singlePoincareTotalV7 {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r₀ : ℕ) (x : SingleCol I J → ℂ) (hw : (x ∘ collapseCol) (Col.scalar : Col I J) ≠ 0)
    {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I J (2*r₀))
      markStopped r₀ d (x ∘ collapseCol) (cutoff b t) (level b d t) (j t))
    {k₁ : ℕ} (hk : 2 ≤ k₁) (p : ℕ) (hp : p.Prime) :
    let d := Fintype.card (MarkWord I J (2*r₀))
    let h := pureCoordinates (2*r₀) (x ∘ collapseCol)
    let e := fun _ : Fin (2*r₀) => (Sum.inl () : SingleCol I J)
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r₀)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      (∀ t, NeZero (seq t ^ k₁)) ∧ (∀ t, aux t ∣ seq t ^ k₁) ∧
      (∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ k₁) ∧
      ∀ᶠ t in atTop, seq t = sampledIndex (F t) (P t) (aux t) ∧
        ConditionedAt (selectCol ∘ e) h (F t) (P t) p k₁
          (stageSize d (level b d t) (j t)) (aux t) ∧
        seq t = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ∧
        ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t))
          (P t) p k₁ (stageSize d (level b d t) (j t)) (aux t) := by
  intro d h e F P
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ hs => hs.1
  obtain ⟨q,sel⟩ := choose_nat_eventually (P := fun t q =>
    ConditionedAt (selectCol ∘ e) h (F t) (P t) p k₁ (stageSize d (level b d t) (j t)) q ∧
    sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) q = sampledIndex (F t) (P t) q ∧
    ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t))
      (P t) p k₁ (stageSize d (level b d t) (j t)) q)
    (singlePoincareJointV7 r₀ x hw hb stop hk p hp)
  obtain ⟨seq,aux,scale,nz,hq,hd,selected⟩ := totalSamplingJointV7 hb hj (by omega : 0 < k₁)
    (P := P) (fun _ _ hl => (Finset.mem_filter.mp hl).2) (sel.mono fun _ hs => hs.1)
  refine ⟨seq,aux,scale,nz,hq,hd,?_⟩
  filter_upwards [selected,sel] with t ht hs
  obtain ⟨ha,hm,hfull⟩ := ht
  rw [ha] at hm ⊢
  exact ⟨hm,hs.1,hm.trans hs.2.1.symm,hs.2.2⟩

#print axioms singlePoincareTotalV7
end Q484.Height
