import Q484.HeightFull.ChosenInclPadic
import Q484.HeightFull.ChartArgument
import Q484.Division.ReceivePadic

namespace Q484.ReceivingFull
open Q484.Crystal Q484.HeightGrid Q484.Signed Q484.Division NumberField IsDedekindDomain
open scoped NumberField

theorem chosen_padic_chart {Base F K I J V : Type} [Field Base] [NumberField Base]
    [Field F] [NumberField F] [Algebra Base F]
    [NontriviallyNormedField K] [CharZero K] {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] {σ : Base →ₐ[ℚ] K}
    {place : Ideal (𝓞 Base)} [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (incl : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField F p place v)
    (iso : ∀ v, Isometry (incl v)) (left right : J → I) (factor : ℕ)
    (idx : V → Option (MarkIndex I J)) (x : MarkParam I J → ℚ_[p])
    (point₀ : V → K) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (hpoint : point₀ = algebraMap ℚ_[p] K ∘ chartArgument left right factor x ∘ idx) :
    (fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)) =
      chartArgument left right factor (algebraMap ℚ_[p] (cmBaseClosure p σ) ∘ x) ∘ idx ∧
    ∀ v, incl v ∘ (algebraMap ℚ_[p] (cmBaseClosure p σ) ∘ x) =
      algebraMap ℚ_[p] (receiveField F p place v) ∘ x := by
  refine ⟨?_, chosen_incl_padic incl iso x⟩
  funext i
  simp only [Function.comp_apply, ← chartArgument_map]
  exact Subtype.ext (congrFun hpoint i)

#print axioms chosen_padic_chart
end Q484.ReceivingFull
