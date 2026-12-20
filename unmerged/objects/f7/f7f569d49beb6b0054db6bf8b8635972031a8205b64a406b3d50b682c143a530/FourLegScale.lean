import Q484.Unnumbered20.NormalOverhead
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- Keep four labels, even if two adjacent positions coincide. -/
theorem four_leg_scale (p : Bool × Bool → ℝ × ℝ)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (f : ProbeImage) (hf : targetImages targets f)
    {Q : Q484.Spectral.OrdinarySystem (Bool × Bool)} {t U ℓ : ℝ}
    (normal : ProbeNormal f.cost p Q t) (hu : 4 ≤ U) (hl : (U^4)⁻¹ ≤ ℓ)
    (incl : cartesianLength (p (false,true)) (p (true,false)) = ℓ)
    (left : cartesianLength (p (false,false)) (p (false,true)) ≤ (U^20)⁻¹)
    (right : cartesianLength (p (true,false)) (p (true,true)) ≤ (U^20)⁻¹) :
    t ≤ 2 * ℓ := by
  have start : TreeSpan p {(false,false)} 0 := TreeSpan.root _
  have second := TreeSpan.step (a := (false,false)) (b := (false,true)) start (by simp) (by simp)
  have third := TreeSpan.step (a := (false,true)) (b := (true,false)) second (by simp) (by simp)
  have last := TreeSpan.step (a := (true,false)) (b := (true,true)) third (by simp) (by simp)
  have allSites : ({(true,true),(true,false),(false,true),(false,false)} : Set (Bool × Bool)) =
      Set.univ := by
    ext i
    rcases i with ⟨a,b⟩
    cases a <;> cases b <;> simp
  rw [allSites] at last
  have net := uniform_network_law targets ord (fun T ht => (ext T ht).extension) terminal
  have bound := (normal.selector rfl).le.trans (uniform_tree_sites net f hf p last)
  have hU : 0 < U := by linarith
  have haux : 2 * (U^20)⁻¹ ≤ (U^4)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div (U^4), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      2 * U^4 ≤ U * U^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U^5 := by ring
      _ ≤ U^20 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [bound,incl,left,right,haux,hl]

#print axioms four_leg_scale
end Q484.Unnumbered20
