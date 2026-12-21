import Mathlib
namespace Q484.AddChange
open MvPolynomial
variable {R S σ τ : Type*} [CommRing R] [CommRing S] [Fintype τ]

theorem actualCoordinateCertificate (F : τ → MvPolynomial σ R) (N : ℕ)
    (h : (Ideal.span (Set.range (X : σ → MvPolynomial σ R))) ^ N ≤
      Ideal.span (Set.range F)) :
    ∃ G : σ → τ → MvPolynomial σ R,
      ∀ i, (X i : MvPolynomial σ R) ^ N = ∑ j, G i j * F j := by
  classical
  have repr : ∀ p ∈ Ideal.span (Set.range F),
      ∃ g : τ → MvPolynomial σ R, p = ∑ j, g j * F j := by
    intro p hp
    change p ∈ Submodule.span (MvPolynomial σ R) (Set.range F) at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨j, rfl⟩ := hp
      refine ⟨fun l => if l = j then 1 else 0, ?_⟩
      simp [ite_mul]
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add p q _ _ ihp ihq =>
      obtain ⟨g, hg⟩ := ihp
      obtain ⟨g', hg'⟩ := ihq
      exact ⟨fun j => g j + g' j, by simp only [add_mul, Finset.sum_add_distrib, ← hg, ← hg']⟩
    | smul a p _ ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨fun j => a * g j, ?_⟩
      rw [smul_eq_mul, hg, Finset.mul_sum]
      simp only [mul_assoc]
  have hi : ∀ i : σ, ∃ g : τ → MvPolynomial σ R,
      (X i : MvPolynomial σ R) ^ N = ∑ j, g j * F j := by
    intro i
    apply repr
    apply h
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) N
  exact ⟨fun i => (hi i).choose, fun i => (hi i).choose_spec⟩

theorem actualEvalCoordinateCertificate (F : τ → MvPolynomial σ R)
    (G : σ → τ → MvPolynomial σ R) (N : ℕ)
    (h : ∀ i, (X i : MvPolynomial σ R) ^ N = ∑ j, G i j * F j)
    (f : R →+* S) (x : σ → S) (i : σ) :
    x i ^ N = ∑ j, eval₂Hom f x (G i j) * eval₂Hom f x (F j) := by
  simpa using congrArg (eval₂Hom f x) (h i)

end Q484.AddChange
