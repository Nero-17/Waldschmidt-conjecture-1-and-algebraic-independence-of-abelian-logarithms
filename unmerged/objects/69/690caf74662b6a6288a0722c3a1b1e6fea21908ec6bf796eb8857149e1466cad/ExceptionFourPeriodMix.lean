import Mathlib

namespace Q484.Crystal

theorem exceptionFourPeriodMix
    {ι κ U : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup U] [Module ℂ U]
    (f : ι → κ → U) (ind : LinearIndependent ℂ (fun z : ι × κ => f z.1 z.2))
    (D E : ι → Matrix κ κ ℂ)
    (hDE : ∀ i, D i * E i = 1) (hED : ∀ i, E i * D i = 1)
    (g : ι → κ → U)
    (hg : ∀ i j, g i j = ∑ a, (D i) a j • f i a) :
    LinearIndependent ℂ (fun z : ι × κ => g z.1 z.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc z
  let e : ι → κ → ℂ := fun i a => ∑ j, c (i,j) * (D i) a j
  have he : ∀ i a, e i a = 0 := by
    intro i a
    have hrewrite : ∑ z : ι × κ, e z.1 z.2 • f z.1 z.2 = 0 := by
      rw [← hc]
      simp only [Fintype.sum_prod_type, e, Finset.sum_smul, hg, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact Fintype.linearIndependent_iff.mp ind (fun z => e z.1 z.2) hrewrite (i,a)
  obtain ⟨i,j⟩ := z
  calc
    c (i,j) = ∑ b, c (i,b) * (E i * D i) j b := by
      simp [hED, Matrix.one_apply]
    _ = ∑ a, e i a * E i j a := by
      simp only [Matrix.mul_apply, Finset.mul_sum, e, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = 0 := by simp [he]
theorem exceptionFourPeriodPrecomp
    {α β U : Type} [AddCommGroup U] [Module ℂ U]
    (f : β → U) (ind : LinearIndependent ℂ f)
    (q : α → β) (hq : Function.Injective q) :
    LinearIndependent ℂ (fun a => f (q a)) := by
  exact ind.comp q hq

end Q484.Crystal

