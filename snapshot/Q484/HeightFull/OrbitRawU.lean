import Q484.SignedFull.DirectSingleWave
import Q484.SignedFull.SplitLocalPerturb
import Q484.SignedFull.LocalPerturb
import Q484.CompareFull.LocalModelEval
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)


theorem LocalModel.localizedOfRawU [NumberField F] {Vars : Type} [Nonempty β]
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F}
    (model : LocalModel D E target power K Cside C g direction τ q χ h₀ ζ left)
    (U : Matrix A₀ A₀ F) (c : ℕ)
    (hU : ((1-U).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A₀:ℝ)*(2*(c:ℝ)))
    (hc : 2*(c:ℝ) ≤ smoothR m)
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r)) :
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let right := jetRight χ q full J (jetOrder m) (movingDirection β h₀) ζ P m
    let single := singleLetters (RetainedBox full m J) (Subtype P) (fun r u => left r u * U) right
    LocalizedLetters D E target power (K+1) Cside C S g direction τ _ single H (d^k*full.card) (m^k)
      (gridS k m) := by
  have hR := smoothR_pos m
  have fee : ((1-U).rank:ℝ) ≤ 1*((smoothR m)^30)⁻¹*Fintype.card A₀ := by
    rw [one_mul,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hR
    rw [mul_assoc,← pow_succ]
    exact hU.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have model' := model.perturb (K₁:=1) (fun r u => left r u * U) (by
    intro r u
    have eq : (left r u * U).map τ - (left r u).map τ =
        ((-left r u) * (1-U)).map τ := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.neg_mul,sub_neg_eq_add,neg_add_eq_sub]
      ext i j
      simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
    rw [eq]
    exact (Nat.cast_le.mpr ((mapped_rank_le _ τ).trans (Matrix.rank_mul_le_right _ _))).trans fee)
  exact model'.localized hk S hindex idx hq hχ

#print axioms LocalModel.localizedOfRawU
end Q484.CompareFull.Split
