import Q484.HeightFull.RankStopMilneSample
import Q484.Division.Places

namespace Q484.Height
open Q484.Main Q484.Signed Q484.Scales Filter NumberField IsDedekindDomain

theorem rankStopTowerPlace {κ : Type} [Fintype κ] [DecidableEq κ] {base : κ} {h : κ → ℂ}
    {b mult p k : ℕ} [Fact p.Prime] {N seq j q deg : ℕ → ℕ} {forms : ℕ → Set (κ → ℤ)}
    (hb : 0 < b) (hm : 2 ≤ mult) (growth : Tendsto N atTop atTop)
    (sample : ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (scaledPool b j t) (q t) ∧
      ConditionedAt base h (forms t) (scaledPool b j t) p k (N t) (q t))
    (scale : PaperScale seq deg)
    {K : Type} [Field K] [NumberField K] {place : Ideal (𝓞 K)} [place.IsMaximal]
    (hv : place ≠ ⊥) (M : ℕ → Type) [∀ i, Field (M i)]
    [∀ i, NumberField (M i)] [∀ i, Algebra K (M i)] :
    ∀ᶠ i in atTop, mult.Coprime (seq i ^ k) ∧ Nonempty ↥(primesOverFinset place (𝓞 (M i))) ∧
      ¬p ∣ seq i ^ k ∧ Nonempty (Fin ⌈(X (seq i))^3⌉₊) := by
  filter_upwards [rankStopMilneSample hb (show 0 < mult by omega) growth sample scale] with i hi
  obtain ⟨v,hv'⟩ := Q484.Division.placesAbove_nonempty (F:=M i) hv
  exact ⟨hi.2.1,⟨⟨v,hv'⟩⟩,hi.1,hi.2.2⟩

#print axioms rankStopTowerPlace
end Q484.Height

