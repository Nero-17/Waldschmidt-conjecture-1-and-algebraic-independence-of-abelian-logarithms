import Q484.SignedFull.SingleStageDiagonal24
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping
open scoped Classical

theorem stageSelect24 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {k : ℕ} (s : A → B) (r : B → A) (hr : Function.LeftInverse r s)
    {h : (Fin k → B) → ℂ} {H : ℕ → ℤ} {ε : ℕ → ℝ} {j : ℕ}
    {K : Type} [Field K] {x : (Fin k → B) → K}
    (hx : x ∈ equationSpace K (stageForms (symmetryForms B k) h H ε j)) :
    (fun a => x (s ∘ a)) ∈ equationSpace K
      (stageForms (symmetryForms A k) (fun a => h (s ∘ a)) H ε j) := by
  rw [equationSpace_iff] at hx ⊢
  intro f hf
  rcases hf with ⟨a,σ,rfl⟩ | ⟨i,hi,hb,he⟩
  · rw [equality_form]
    have eq := hx _ (Or.inl ⟨s ∘ a,σ,rfl⟩)
    rw [equality_form] at eq
    exact eq
  let g := fun b : Fin k → B => if s ∘ (r ∘ b) = b then f (r ∘ b) else 0
  have ev (L : Type) [Field L] (y : (Fin k → B) → L) :
      integralForm L g y = integralForm L f (fun a => y (s ∘ a)) := by
    symm
    refine Finset.sum_of_injective (fun a : Fin k → A => s ∘ a)
      (fun a b hab => funext fun t => hr.injective (congrFun hab t)) (fun a _ => Finset.mem_univ _) ?_ ?_
    · intro b _ hn
      have ne : s ∘ (r ∘ b) ≠ b := fun eq => hn ⟨r ∘ b,Finset.mem_univ _,eq⟩
      simp [g,ne]
    · intro a _
      have eq : r ∘ (s ∘ a) = a := funext fun t => hr (a t)
      simp only [g,eq,ite_true]
  have hg : g ∈ stageForms (symmetryForms B k) h H ε j := by
    refine Or.inr ⟨i,hi,?_,by rw [ev]; exact he⟩
    intro b
    unfold g
    split
    · exact hb _
    · exact (by simpa using (abs_nonneg (f (r ∘ b))).trans (hb (r ∘ b)))
  exact (ev K x).symm.trans (hx g hg)
#print axioms stageSelect24
end Q484.Height
