import Q484.Division.MarkedAbove

namespace Q484.Crystal.NeroFirstCopy
open NumberField Q484.Division IsDedekindDomain

theorem fixedUniqueOriented {L E K : Type} [Field L] [NumberField L]
    [NormedField E] [IsUltrametricDist E] [Field K] [NumberField K] [Algebra L K]
    [Fact (Nat.Prime 3)] (ι : L →+* E) (hn : ‖(3 : E)‖ = (3 : ℝ)⁻¹)
    (lift : E →+* K) (hlift : ∀ x, lift (ι x) = algebraMap L K x) :
    let v₀ := markedPlace ι
    letI := markedPlace_isMaximal ι (p := 3) (by decide) (by simpa using hn)
    letI := markedPlace_liesOver ι (p := 3) (by decide) (by simpa using hn)
    ∃ ρ : ∀ v : ↥(primesOverFinset v₀ (𝓞 K)), E →+* receiveField K 3 v₀ v,
      ∀ v x, ρ v (ι x) = algebraMap K (receiveField K 3 v₀ v) (algebraMap L K x) := by
  intro v₀
  letI := markedPlace_isMaximal ι (p := 3) (by decide) (by simpa using hn)
  letI := markedPlace_liesOver ι (p := 3) (by decide) (by simpa using hn)
  refine ⟨fun v => (algebraMap K (receiveField K 3 v₀ v)).comp lift, ?_⟩
  intro v x
  rw [RingHom.comp_apply, hlift]

#print axioms fixedUniqueOriented
end Q484.Crystal.NeroFirstCopy

