import Q484.HeightFull.RankStopActualPlace
import Q484.Division.ReceivePadic
import Q484.JointCrystal.Entry75JinSlots
namespace Q484.CompareFull.Split
open NumberField IsDedekindDomain Q484.Division Q484.HeightGrid Q484.Crystal
variable {A V W : Type} [NormedField A] {L : W → Type} [∀ v, NormedField (L v)]

theorem chosenJinIncl (incl : ∀ v : W, A →+* L v)
    (hi : ∀ v a, ‖incl v a‖ = ‖a‖) (pt : V → A) :
    ∀ v i, ‖(incl v ∘ pt) i‖ = ‖pt i‖ :=
  fun v i => hi v (pt i)

theorem chosenJinInclBound (incl : ∀ v : W, A →+* L v)
    (hi : ∀ v a, ‖incl v a‖ ≤ ‖a‖) (pt : V → A) (i : V) {C : ℝ}
    (hz : ‖pt i‖ ≤ C) : ∀ v, ‖(incl v ∘ pt) i‖ ≤ C :=
  fun v => (hi v (pt i)).trans hz

variable {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
  [Algebra Base F]
variable (F) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base))
  [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]

theorem chosenJinActualIncl :
    ∀ v a, ‖rankStopActualIncl F p place v a‖ = ‖a‖ := by
  intro v a
  unfold rankStopActualIncl
  rw [norm_algebraMap']

theorem chosenJinActualPt (pt : V → ℚ_[p]) :
    ∀ v i, ‖(rankStopActualIncl F p place v ∘ pt) i‖ = ‖pt i‖ :=
  chosenJinIncl _ (chosenJinActualIncl F p place) pt

theorem chosenJinActualLift (D : Type) [NormedField D]
    (ρ : ∀ v : ↥(primesOverFinset place (𝓞 F)), receiveField F p place v →+* D)
    (hρ : ∀ v a, ‖ρ v a‖ = ‖a‖) (pt : V → ℚ_[p]) :
    ∀ v i, ‖(ρ v ∘ rankStopActualIncl F p place v ∘ pt) i‖ = ‖pt i‖ := by
  intro v i
  rw [Function.comp_apply,hρ,chosenJinActualPt]

theorem chosenJinActualSlot {I J ι κ : Type} (z : MarkParam I J → ℚ_[p])
    (t : Option (Col ι κ) → ℚ_[p]) :
    (∀ v i, ‖(rankStopActualIncl F p place v ∘ jinSlots z t) (jinOldSlot ι κ i)‖ = ‖z i‖) ∧
    (∀ v j, ‖(rankStopActualIncl F p place v ∘ jinSlots z t) (jinDirectionSlot I J j)‖ = ‖t j‖) := by
  constructor
  · intro v i
    rw [chosenJinActualPt,show jinSlots z t (jinOldSlot ι κ i) = z i from congrFun (jinSlots_old z t) i]
  · intro v j
    rw [chosenJinActualPt,jinSlots_direction]
#print axioms chosenJinIncl
#print axioms chosenJinInclBound
#print axioms chosenJinActualIncl
#print axioms chosenJinActualPt
#print axioms chosenJinActualLift
#print axioms chosenJinActualSlot
end Q484.CompareFull.Split

