import JActualAppFourSite
import Q484.Tensor.ProbeNormalSelector
import Q484.Spectral.PlacedRestrictionCost
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical

theorem actualImageLog29 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ) (H : OrdinarySystem S) (a : ℝ)
    (hn : ProbeNormal f.cost p H a) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) : f.cost S p D V = a * logb 2 (H.value D V) := by
  by_cases h : V = 0
  · subst V
    obtain ⟨T,ht,b,g,hg⟩ := hf
    rw [hg.value, ht.1.zero, H.zero]
    simp [logb]
  exact hn.value _ _ h

theorem actualPositiveSum29 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : Fin 4 → ℝ × ℝ) (D : Fin 4 → Type) [∀ i, Fintype (D i)]
    (V W : (∀ i, D i) → ℂ) :
    let a := f.cost (Fin 4) p (fun i => i ∈ (Set.univ : Set (Fin 4)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))
    0 < a → f.cost (Fin 4) p D (V+W) ≤ a * logb 2
      ((2:ℝ)^(f.cost (Fin 4) p D V/a) + (2:ℝ)^(f.cost (Fin 4) p D W/a)) := by
  intro a ha
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨H,t,hn⟩ := net.normal f hf (Fin 4) p
  have hta : t = a := hn.selector rfl
  rw [hta] at hn
  have hcost := actualImageLog29 f hf p H a hn D
  rw [hcost, hcost V, hcost W, mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ ha.ne']
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have lift (X : (∀ i, D i) → ℂ) :
      H.value D X ≤ (2:ℝ) ^ logb 2 (H.value D X) ∧ 1 ≤ (2:ℝ) ^ logb 2 (H.value D X) := by
    by_cases hx : X = 0
    · simp [hx, H.zero, logb]
    have one := ordinary_one_le X hx (H.value D) (H.value (fun _ => Unit)) (H.mono _ _) H.unit
    have he : (2:ℝ) ^ logb 2 (H.value D X) = H.value D X := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      unfold logb
      rw [show log 2 * (log (H.value D X) / log 2) = log (H.value D X) by field_simp [h2.ne'], exp_log (zero_lt_one.trans_le one)]
    rw [he]
    exact ⟨le_rfl,one⟩
  apply mul_le_mul_of_nonneg_left _ ha.le
  unfold logb
  apply div_le_div_of_nonneg_right _ h2.le
  by_cases h : V+W = 0
  · rw [h, H.zero, log_zero]
    exact log_nonneg ((lift V).2.trans (le_add_of_nonneg_right (by positivity)))
  have one := ordinary_one_le _ h (H.value D) (H.value (fun _ => Unit)) (H.mono _ _) H.unit
  apply log_le_log (zero_lt_one.trans_le one)
  have sum := spectral_sum_le (d := D) (fun j : Bool => if j then V else W)
    (H.value D) (H.value (fun i => Bool × D i)) (H.mono _ _) (H.add D Bool)
  have bound : H.value D (V+W) ≤ H.value D V + H.value D W := by
    simpa [Fintype.sum_bool, add_comm] using sum
  exact bound.trans (add_le_add (lift V).1 (lift W).1)

#print axioms actualPositiveSum29
end Q484.Spectral
