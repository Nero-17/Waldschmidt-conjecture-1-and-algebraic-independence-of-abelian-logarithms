import JQNRankDisks
import JQNRankMW
namespace Q484.JQNRankDisks
variable {K E V : Type*} [Field K]
    (emb : E → K →+* ℂ) (partner : E → E)
    (conj : ∀ e x, emb (partner e) x = star (emb e x))
include conj in
theorem centre_conj (e : E) (y d : K) :
    -emb (partner e) (y / d) = star (-emb e (y / d)) := by
  rw [conj, star_neg]
include conj in
theorem crt_of_rep_discs {ι : Type*} (good : V → Prop) [DecidablePred good]
    (scale radius β γ : ℝ) (place : E → V) (same : ∀ e, place (partner e) = place e)
    (reps : Set E) (covers : ∀ e, e ∈ reps ∨ partner e ∈ reps)
    (localMod : ι → AddSubgroup K) (target : ι → K)
    (I : AddSubgroup K) (incl : ∀ i, I ≤ localMod i)
    (d y : K) (hd : d ≠ 0)
    (crt : ∀ i, ∃ u ∈ localMod i, y - d * target i = d * u)
    (approx : ∃ z ∈ I, ∀ e ∈ reps, ‖emb e z - (-emb e (y / d))‖ ≤
      discRadius good scale radius β γ (place e)) :
    ∃ x : K, (∀ i, x - target i ∈ localMod i) ∧
      ∀ e, ‖emb e x‖ ≤ discRadius good scale radius β γ (place e) := by
  refine Q484.fwTranslatedCRTPoint emb (fun e => discRadius good scale radius β γ (place e))
    localMod target I incl d y hd crt ?_
  obtain ⟨z, hz, bound⟩ := approx
  refine ⟨z, hz, ?_⟩
  intro e
  rcases covers e with he | he
  · exact bound _ he
  · have h := bound _ he
    rw [same, conj e z, centre_conj emb partner conj e y d, ← star_sub, norm_star] at h
    exact h
end Q484.JQNRankDisks
