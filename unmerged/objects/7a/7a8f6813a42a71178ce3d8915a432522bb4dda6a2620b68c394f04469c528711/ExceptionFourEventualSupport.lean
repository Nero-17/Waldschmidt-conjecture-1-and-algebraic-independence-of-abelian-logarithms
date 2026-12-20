import Q484.Crystal.ExceptionFourRationalSupport
namespace Q484.Crystal
open Q484.Stopping Filter
variable {ι Λ Z U : Type} [Fintype ι] [Finite Λ] {M C : Λ → Type}
    [∀ l, Fintype (M l)] [∀ l, Finite (C l)]

/-- Stability under a family passes to its linear span, including the
matrix units used to remove the fixed source periods. -/
theorem exceptionFourStableSpan (F : Set (ι → ℤ))
    (T : U → ((ι → ℂ) →L[ℂ] (ι → ℂ)))
    (stable : ∀ w ∈ equationSpace ℂ F, ∀ u, T u w ∈ equationSpace ℂ F)
    (A : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ha : A ∈ Submodule.span ℂ (Set.range T))
    (w : ι → ℂ) (hw : w ∈ equationSpace ℂ F) : A w ∈ equationSpace ℂ F := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact stable w hw u
  | zero => simpa using (equationSpace ℂ F).zero_mem
  | add x y _ _ hx hy => exact (equationSpace ℂ F).add_mem hx hy
  | smul a x _ hx => exact (equationSpace ℂ F).smul_mem a hx

theorem exceptionFourEventualSupport (F : ℕ → Set (ι → ℤ))
    (h : ι → ℂ) (T : U → ((ι → ℂ) →L[ℂ] (ι → ℂ)))
    (b : ∀ l, M l → ι → ℚ) (v : ∀ l, M l → C l → ℂ)
    (hv : ∀ l, LinearIndependent ℚ (v l))
    (units : ∀ l, ∀ a : C l, ∃ A ∈ Submodule.span ℂ (Set.range T),
      A h = (fun i => ∑ j, v l j a * (b l j i : ℂ)))
    (alg : ∀ l j a, IsAlgebraic ℚ (v l j a))
    (stable : ∀ᶠ r in atTop, ∀ w ∈ equationSpace ℂ (F r), ∀ u,
      T u w ∈ equationSpace ℂ (F r))
    (close : ∀ A : (ι → ℂ) →L[ℂ] (ι → ℂ), (∀ i, IsAlgebraic ℚ (A h i)) →
      (∀ᶠ r in atTop, ∀ w ∈ equationSpace ℂ (F r), A w ∈ equationSpace ℂ (F r)) →
      ∀ᶠ r in atTop, A h ∈ equationSpace ℂ (F r))
    (sample : Z → ι → ℂ)
    (hs : ∀ z, sample z ∈ Submodule.span ℂ
      (Set.range fun t : Σ l, M l => fun i => (b t.1 t.2 i : ℂ))) :
    ∀ᶠ r in atTop, ∀ z, sample z ∈ equationSpace ℂ (F r) := by
  have all : ∀ᶠ r in atTop, ∀ l, ∀ a : C l,
      (fun i => ∑ j, v l j a * (b l j i : ℂ)) ∈ equationSpace ℂ (F r) := by
    apply eventually_all.mpr
    intro l
    apply eventually_all.mpr
    intro a
    obtain ⟨A,ha,he⟩ := units l a
    simp only [← he]
    apply close A
    · intro i
      rw [he]
      apply mem_algebraicClosure_iff.mp
      apply (algebraicClosure ℚ ℂ).sum_mem
      intro j _
      apply (algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr (alg l j a))
      simpa using (algebraicClosure ℚ ℂ).algebraMap_mem (b l j i)
    · exact stable.mono fun r hr => exceptionFourStableSpan (F r) T hr A ha
  exact all.mono fun r hr z => exceptionFourRationalSupport (F r) b v hv hr (hs z)

#print axioms exceptionFourEventualSupport
end Q484.Crystal


