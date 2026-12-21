import JMNRankSections
open scoped TensorProduct
namespace Q484.PositiveSection

theorem regularChartPolynomial {F B I : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] (z : I → B) (p : MvPolynomial I ℂ) :
    ∃ a : B ⊗[F] ℂ, ∀ x : B →ₐ[F] ℂ,
      chartEval x a = MvPolynomial.eval (fun i => x (z i)) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨(1 : B) ⊗ₜ[F] c, ?_⟩
    intro x
    rw [MvPolynomial.eval_C]
    change x 1 * c = c
    rw [map_one, one_mul]
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a + b, ?_⟩
    intro x
    rw [map_add, map_add, ha, hb]
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a * (z i ⊗ₜ[F] (1 : ℂ)), ?_⟩
    intro x
    have hz : chartEval x (z i ⊗ₜ[F] (1 : ℂ)) = x (z i) := by
      change x (z i) * 1 = x (z i)
      exact mul_one _
    rw [map_mul, map_mul, ha, hz, MvPolynomial.eval_X]

theorem regularChartWeightedImage {F B I : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] (z : I → B) (M : ℕ)
    (p : MvPolynomial I ℂ) :
    (fun x : B →ₐ[F] ℂ =>
      MvPolynomial.eval (fun i => x (z i)) p * frame z x ^ M) ∈
      AddSubgroup.closure (Set.range (fun t : B × ℂ =>
        fun x : B →ₐ[F] ℂ => chartEval x (t.1 ⊗ₜ[F] t.2) * frame z x ^ M)) := by
  obtain ⟨a,ha⟩ := regularChartPolynomial (F := F) z p
  apply (weightedChartImage (F := F) z M _).mp
  exact ⟨a,fun x => congrArg (fun c => c * frame z x ^ M) (ha x)⟩

end Q484.PositiveSection
