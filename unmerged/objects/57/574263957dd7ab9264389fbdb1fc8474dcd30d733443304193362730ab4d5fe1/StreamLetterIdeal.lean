import Q484.SingleCrystal.StreamPrincipalWord
namespace Q484.CompareFull
open Q484.Smooth Q484.MovingCompare Q484.HeightGrid.Direct Q484.Local NumberField
open scoped Classical NumberField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {k d m slots J : ℕ} {β I G K : Type} [Field K] [NumberField K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))


theorem singleLetterIdeal
    (raw : BoundedFrequency d m → Matrix F F K) (U : Matrix F F K)
    (right : UnitSign → Matrix Rows Rows K)
    {costL costR archL archR : ℝ}
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (hall : ∀ (σ : K →+* ℂ) a i j, ‖σ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL)
    {D : Ideal (𝓞 K)} (hD : D ≠ ⊥) (hlog : normalizedLogNorm D ≤ costR)
    (hden : ∀ a i j, IdealClears D (right a i j))
    (harch : ∀ (σ : K →+* ℂ) a i j, ‖σ (right a i j)‖ ≤ (2:ℝ)^archR)
    : let Z := singleLetters T Y (fun _ a => raw a * U) right
      ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ normalizedLogNorm I ≤ costL+costR ∧
        (∀ s i j, IdealClears I (Z s i j)) ∧
        ∀ s (σ : K →+* ℂ) i j, ‖σ (Z s i j)‖ ≤ (2:ℝ)^(max (max archL archR) 0) := by
  obtain ⟨E,hE,hlogE,clear⟩ := jointEnvelope.ideal env
  have hnorm : normalizedLogNorm (E*D) ≤ costL+costR := by
    have h := directIdealUnionCost hE hD
    rw [← add_div] at h
    exact (le_of_eq ((div_left_inj' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp h)).trans
      (add_le_add hlogE hlog)
  have hz : IdealClears (E*D) (0:K) := fun _ _ => ⟨0,by simp⟩
  refine ⟨E*D,mul_ne_zero hE hD,hnorm,?_,?_⟩
  · intro s i j
    cases s with
    | inl z =>
      simp only [singleLetters,Sum.elim_inl,fieldOriginalShift,Matrix.of_apply]
      split_ifs <;> first | exact hz | exact (clear _ ⟨z.2,_,_,rfl⟩).restrict Ideal.mul_le_left
    | inr a => exact (hden a i j).restrict Ideal.mul_le_right
  · intro s σ i j
    cases s with
    | inl z =>
      simp only [singleLetters,Sum.elim_inl,fieldOriginalShift,Matrix.of_apply]
      split_ifs
      · exact (hall σ z.2 _ _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          ((le_max_left _ _).trans (le_max_left _ _)))
      all_goals rw [map_zero,norm_zero]; positivity
    | inr a => exact (harch σ a i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((le_max_right _ _).trans (le_max_left _ _)))

#print axioms singleLetterIdeal
end
end Q484.CompareFull

namespace Q484.CompareFull
open Q484.MovingCompare Q484.Local NumberField
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

set_option backward.isDefEq.respectTransparency true
theorem jetLetterIdeal {k d N : ℕ} [NeZero N] {β G K σ : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Fintype σ] [DecidableEq σ]
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset σ) (J J₀ : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] [Fintype (Subtype P)] (m : ℕ) {c₀ : ℕ} {b : ℝ}
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b) (hb : 0 ≤ b) (hc : 0 < c₀)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {costL archL archR : ℝ}
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) costL)
    (ha : ∀ (ψ : K →+* ℂ) a i j, ‖ψ ((raw a * U) i j)‖ ≤ (2:ℝ)^archL) :
    let T := J + full.card * (m-1)
    let den := Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial
    let B := RetainedBox full m J
    let Rows := Subtype P × ((B × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) * (Fintype.card σ : ℝ) *
      b * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T ≤ (2:ℝ)^archR →
    let Z := singleLetters B (Subtype P) (fun _ a => raw a * U) (jetRight χ q full J J₀ v ζ P m)
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ normalizedLogNorm I ≤ costL + Real.log (den:ℝ) ∧
        (∀ s i j, IdealClears I (Z s i j)) ∧
        ∀ s (σ : K →+* ℂ) i j, ‖σ (Z s i j)‖ ≤ (2:ℝ)^(max (max archL archR) 0) := by
  intro T den B Rows harch
  have hp : 0 < den := by
    unfold den
    exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos (pow_pos hc _)) (Nat.factorial_pos _)
  obtain ⟨hden,hbound⟩ := jetDen χ q full J J₀ v ζ P m hχ hroot hdv hall hb
  exact singleLetterIdeal B (Subtype P) raw U (jetRight χ q full J J₀ v ζ P m)
    env ha (natCast_span_ne_bot hp) (by rw [normalizedLogNorm_natCast]) hden
    (fun ψ a i j => (hbound a ψ i j).trans harch)

#print axioms jetLetterIdeal
end Q484.CompareFull

