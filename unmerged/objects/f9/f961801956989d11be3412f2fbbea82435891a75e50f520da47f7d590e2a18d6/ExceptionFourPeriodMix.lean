import Mathlib

namespace Q484.Crystal

theorem exceptionFourPeriodMix
    {ι κ U : Type} [Fintype ι] [Fintype κ]
    [Field ℂ] [AddCommGroup U] [Module ℂ U]
    (f : ι → κ → U) (ind : LinearIndependent ℂ (fun z : ι × κ => f z.1 z.2))
    (D : ι → Matrix κ κ ℂ) (hD : ∀ i, IsUnit (D i))
    (g : ι → κ → U)
    (hg : ∀ i j, g i j = ∑ a, (D i) a j • f i a) :
    LinearIndependent ℂ (fun z : ι × κ => g z.1 z.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc z
  let e : ι → κ → ℂ := fun i a => ∑ j, c (i,j) * (D i) a j
  have he : ∀ i a, e i a = 0 := by
    intro i a
    have hzero : ∑ z, c z • g z.1 z.2 = 0 := by
      simpa [Fintype.sum_prod_type, smul_eq_mul, hg, Finset.smul_sum,
        Finset.sum_smul, mul_comm, mul_left_comm, mul_assoc] using hc
    have hrewrite : ∑ z, e z.1 z.2 • f z.1 z.2 = 0 := by
      simpa [e, Fintype.sum_prod_type, smul_eq_mul, hg, Finset.smul_sum,
        Finset.sum_smul, mul_comm, mul_left_comm, mul_assoc] using hzero
    exact Fintype.linearIndependent_iff.mp ind _ hrewrite (i,a)
  have hmat : ∀ i j, c (i,j) = ∑ a, e i a * (D i)⁻¹ a j := by
    intro i j
    rw [show c (i,j) = ∑ a, (∑ b, c (i,b) * (D i) b a) * (D i)⁻¹ a j by
      simp [Matrix.mul_apply, Matrix.inv_def, hD i]]
    simp [e, he]
  rw [hmat]
  simp [he]

theorem exceptionFourPeriodPrecomp
    {α β U : Type} [AddCommGroup U] [Module ℂ U]
    (f : β → U) (ind : LinearIndependent ℂ f)
    (q : α → β) (hq : Function.Injective q) :
    LinearIndependent ℂ (fun a => f (q a)) := by
  exact ind.comp q hq

end Q484.Crystal
