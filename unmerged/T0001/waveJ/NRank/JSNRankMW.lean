import JSNRankDisks
namespace Q484
open JQNRankDisks
theorem fwCRTGoodBad {F ι V : Type} [Field F] [NumberField F]
    (good : V → Prop) [DecidablePred good] (P R B C : ℝ)
    (place : (F →ₐ[ℚ] ℂ) → V) (partner : (F →ₐ[ℚ] ℂ) → (F →ₐ[ℚ] ℂ))
    (same : ∀ e, place (partner e) = place e)
    (conj : ∀ e x, partner e x = star (e x))
    (reps : Set (F →ₐ[ℚ] ℂ)) (covers : ∀ e, e ∈ reps ∨ partner e ∈ reps)
    (localMod : ι → AddSubgroup F) (target : ι → F)
    (I : AddSubgroup F) (incl : ∀ i, I ≤ localMod i)
    (d y : F) (hd : d ≠ 0)
    (crt : ∀ i, ∃ u ∈ localMod i, y - d * target i = d * u)
    (fw : ∃ z ∈ I, ∀ e ∈ reps, ‖e z - (-e (y / d))‖ ≤ discRadius good P R B C (place e)) :
    ∃ x : F, (∀ i, x - target i ∈ localMod i) ∧ ∀ e : F →ₐ[ℚ] ℂ,
      (good (place e) → ‖e x‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2))) ∧
      (¬good (place e) → ‖e x‖ ≤ (2 : ℝ) ^ (-(P * R ^ B))) := by
  obtain ⟨x,hx,hr⟩ := crt_of_rep_discs (fun e : F →ₐ[ℚ] ℂ => e.toRingHom)
    partner conj good P R B C place same reps covers localMod target I incl d y hd crt fw
  refine ⟨x,hx,fun e => ?_⟩
  have h := hr e
  constructor <;> intro he <;> simpa [discRadius, logRadius, he] using h
end Q484
