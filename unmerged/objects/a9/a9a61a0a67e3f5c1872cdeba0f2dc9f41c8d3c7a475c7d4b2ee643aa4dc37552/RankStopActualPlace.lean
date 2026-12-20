import Q484.Division.MarkedAbove
import Q484.HeightGrid.Shear

namespace Q484.CompareFull.Split
open NumberField IsDedekindDomain Q484.Division Q484.HeightGrid Q484.Crystal MvPolynomial
open scoped Classical
variable {Base F L Cp : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
  [Algebra Base F] {p : ℕ} [hp : Fact p.Prime]
  [NormedField Cp] [IsUltrametricDist Cp]

theorem rankStopActualPlace (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (φ : Base →+* Cp) :
    (markedPlace φ).IsMaximal ∧ (markedPlace φ).LiesOver (Ideal.span {(p : ℤ)}) ∧
    (Ideal.span {(p : ℤ)}).IsMaximal := by
  have hn : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] Cp) p, norm_algebraMap', Padic.norm_p]
  have h : p.Prime := Fact.out
  exact ⟨markedPlace_isMaximal φ h hn, markedPlace_liesOver φ h hn, intPrime_isMaximal h⟩

theorem rankStopActualOver (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    {A : Type} [Field A] [Algebra Base A] [Algebra F A] [IsScalarTower Base F A]
    (emb : A →+* Cp) :
    Nonempty ↥(primesOverFinset (markedPlace (emb.comp (algebraMap Base A))) (𝓞 F)) := by
  have hn : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] Cp) p, norm_algebraMap', Padic.norm_p]
  refine ⟨⟨_, markedPlace_mem _ (emb.comp (algebraMap F A)) ?_ (Fact.out : p.Prime) hn⟩⟩
  intro x
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply Base F A]

theorem rankStopActualProduct [Field L] [NumberField L] [Algebra L ℂ] [Algebra L F]
    (τ : F →ₐ[ℚ] ℂ) (hτ : ∀ a : L, τ (algebraMap L F a) = algebraMap L ℂ a)
    (V U : Type) [Nonempty V] (N : ℕ) :
    Nonempty (V × (U → Fin (N+1)) × (F →ₐ[L] ℂ)) := by
  exact ⟨⟨Classical.arbitrary V, fun _ => 0, { τ.toRingHom with commutes' := hτ }⟩⟩

variable (F p) (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]

noncomputable abbrev rankStopActualIncl (v : ↥(primesOverFinset place (𝓞 F))) :
    ℚ_[p] →+* receiveField F p place v := algebraMap ℚ_[p] _

theorem rankStopActualRoot {I J : Type} (x : MarkParam I J → ℚ_[p])
    (f : MvPolynomial (MarkIndex I J) ℚ) (hf : aeval (projectMarks x) f = 0)
    (v : ↥(primesOverFinset place (𝓞 F))) :
    aeval (projectMarks (rankStopActualIncl F p place v ∘ x)) f = 0 := by
  let g : ℚ_[p] →ₐ[ℚ] receiveField F p place v :=
    { rankStopActualIncl F p place v with commutes' := by intro a; simp }
  have he : (aeval (projectMarks (rankStopActualIncl F p place v ∘ x)) :
      MvPolynomial (MarkIndex I J) ℚ →ₐ[ℚ] receiveField F p place v) =
      g.comp (aeval (projectMarks x)) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X]
    rfl
  rw [he, AlgHom.comp_apply, hf, map_zero]

#print axioms rankStopActualPlace
#print axioms rankStopActualOver
#print axioms rankStopActualProduct
#print axioms rankStopActualRoot
end Q484.CompareFull.Split

