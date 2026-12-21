import JSAppSelector

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

variable {V S α E : Type} [Fintype V] [Fintype α] [Nonempty S]
    (e : S → V) (edges : Finset E) (src dst : E → V) (root : V)
    (connected : ∀ v, Relation.ReflTransGen
      (fun a b => ∃ k ∈ edges,
        (src k = a ∧ dst k = b) ∨ (src k = b ∧ dst k = a)) root v)

include connected in
theorem selector_complex25 (y : S → α) :
    (∑ f : V → α, if f ∘ e = y then
      (∏ k ∈ edges, if f (src k) = f (dst k) then (1 : ℂ) else 0) else 0) =
      if ∀ i j, y i = y j then (1 : ℂ) else 0 := by
  simpa only [Complex.ofReal_sum, Complex.ofReal_prod, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero] using
    congrArg Complex.ofReal (selector_contraction25 e y edges src dst root connected)

/- Appendix B 5103–5105. Contracting a complex coefficient array against
the selector retains exactly one contribution per common branch. -/
include connected in
theorem selector_branch_sum25 [Fintype S] (C : (S → α) → ℂ) :
    (∑ y : S → α, (∑ f : V → α, if f ∘ e = y then
      (∏ k ∈ edges, if f (src k) = f (dst k) then (1 : ℂ) else 0) else 0) *
        C y) = ∑ a : α, C (fun _ => a) := by
  have entry (y : S → α) :
      (∑ f : V → α, if f ∘ e = y then
        (∏ k ∈ edges, if f (src k) = f (dst k) then (1 : ℂ) else 0) else 0) =
        if ∀ i j, y i = y j then (1 : ℂ) else 0 := by
    convert! selector_complex25 e edges src dst root connected y using 1 <;> congr! 6
  simp only [entry]
  simp only [ite_mul,
    one_mul, zero_mul, ← Finset.sum_filter]
  obtain ⟨s⟩ := ‹Nonempty S›
  symm
  refine Finset.sum_bij (fun a _ => fun _ : S => a) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  · intro a _ b _ h
    exact congrFun h s
  · intro y hy
    exact ⟨y s, Finset.mem_univ _, funext fun i => (Finset.mem_filter.mp hy).2 s i⟩
  · intro _ _
    rfl

end Q484.Crystal.NeroFirstCopy


