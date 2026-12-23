import U29PlacedStepSeparate
import Q484.Unnumbered20.FourLegScale
import Q484.Spectral.Selector

namespace Q484.Unnumbered20
open Real Q484.Spectral Q484.Tensor
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

private theorem localPairSum {S : Type} [Fintype S] (G : OrdinarySystem S)
    (D : S → Type) [∀ i, Fintype (D i)] {V M R : (∀ i, D i) → ℂ}
    (eq : V = M + R) {b d : ℝ}
    (hm : G.placed id D M ≤ b) (hr : G.placed id D R ≤ d) :
    G.placed id D V ≤ b + d := by
  let T := fun i : Bool => if i then M else R
  have hs := spectral_sum_le (d := D) T (G.placed id D)
    (G.placed id (fun i => Bool × D i)) (G.placedMono id)
    (G.placedBlock id Function.surjective_id D Bool)
  simp only [Fintype.sum_bool, T, ite_true, Bool.false_eq_true, ite_false] at hs
  rw [eq]
  exact hs.trans (add_le_add hm hr)

private theorem localCostExcess {a U ℓ b cost val : ℝ} (ha : 0 < a)
    (hv : 0 < val) (eq : cost = a * (log val / log 2))
    (hs : val ≤ exp (b * log 2 / a) +
      exp ((b - 350 * ℓ * (log U / log 2)) * log 2 / a)) :
    cost - b ≤ a * (log (1 + exp (-350 * ℓ * log U / a)) / log 2) := by
  refine selectorPositive (main := b) (corr := b - 350 * ℓ * (log U / log 2))
    ha le_rfl le_rfl ?_
  have ht : 0 < log 2 := Real.log_pos (by norm_num)
  rw [eq,mul_assoc,div_mul_cancel₀ _ ht.ne',mul_div_cancel_left₀ _ ha.ne',Real.exp_log hv]
  exact hs

/- U29_four, local selector term before summing over the tree.
Instantiate x with the four actual stations and A,B with the actual A₁,A₀.
The tree construction must supply horiz, incl, left, right and hd, the
rank and size estimates must discharge hA,hB,hcard,haux and the admissible
target construction must give ord, ext, terminal, hf and this local normal.
This statement leaves the global tree summation and those inputs open. -/
theorem u29LocalStepSelectorExcess {C H : Type} [Fintype C] [Fintype H]
    (G : OrdinarySystem (Bool × Bool)) (x : Bool × Bool → ℝ × ℝ)
    (a U ℓ u c h : ℝ) {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : Q484.Spectral.fixedTerminalFlux targets)
    {f : ProbeImage} (hf : targetImages targets f) (normal : ProbeNormal f.cost x G a)
    (hu : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hproj : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h)
    (horiz : cartesianLength (x (false,false)) (x (true,true)) = u)
    (incl : cartesianLength (x (false,true)) (x (true,false)) = ℓ)
    (left : cartesianLength (x (false,false)) (x (false,true)) ≤ (U^20)⁻¹)
    (right : cartesianLength (x (true,false)) (x (true,true)) ≤ (U^20)⁻¹)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    let δ := f.cost (Bool × Bool) x (correctionTarget C H) (actualStep L A B) - (u*c + ℓ*h)
    a ≤ 2 * ℓ ∧
    (a = 0 ∨ actualStep L A B = 0 → δ ≤ 0) ∧
    (0 < a → δ ≤ a * (log (1 + exp (-350 * ℓ * log U / a)) / log 2) ∧
      a * (log (1 + exp (-350 * ℓ * log U / a)) / log 2) ≤
        2 * ℓ * (log (1 + (U ^ 175)⁻¹) / log 2)) := by
  intro δ
  have scale := four_leg_scale x targets ord ext terminal f hf normal hu hl incl left right
  have hu₀ : 0 ≤ u := by
    rw [← horiz]
    exact Real.sqrt_nonneg _
  have hl₀ : 0 ≤ ℓ := hu₀.trans hproj
  have bound : 0 ≤ u*c + ℓ*h := add_nonneg (mul_nonneg hu₀ hc₀) (mul_nonneg hl₀ hh₀)
  have zero : a = 0 ∨ actualStep L A B = 0 → δ ≤ 0 := by
    intro hz
    dsimp only [δ]
    apply sub_nonpos.mpr
    by_cases hstep : actualStep L A B = 0
    · obtain ⟨T,hT,k,p,realized⟩ := hf
      rw [hstep,realized.value,(ord T hT).zero,mul_zero]
      exact bound
    · have eq : f.cost (Bool × Bool) x (correctionTarget C H) (actualStep L A B) =
          a * (log (G.placed id (correctionTarget C H) (actualStep L A B)) / log 2) :=
        normal.placed id (correctionTarget C H) _ hstep
      rw [eq,hz.resolve_right hstep,zero_mul]
      exact bound
  refine ⟨scale,zero,?_⟩
  intro ha
  refine ⟨?_,selectorExcess (by linarith only [hu]) ha scale⟩
  by_cases hstep : actualStep L A B = 0
  · exact (zero (Or.inr hstep)).trans (mul_nonneg ha.le
      (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))
        (Real.log_nonneg (by norm_num))))
  obtain ⟨eq,hm,hr,_⟩ := u29PlacedStepSeparate G id Function.surjective_id x a U ℓ u c h
    ord hf normal hu hl hproj hd hc ha horiz incl left right hcard haux L A B hA hB
  dsimp only [δ]
  exact localCostExcess ha (G.placedPositive id (correctionTarget C H) _ hstep)
    (normal.placed id (correctionTarget C H) _ hstep)
    (localPairSum G (correctionTarget C H) eq hm hr)

#print axioms u29LocalStepSelectorExcess
end Q484.Unnumbered20
