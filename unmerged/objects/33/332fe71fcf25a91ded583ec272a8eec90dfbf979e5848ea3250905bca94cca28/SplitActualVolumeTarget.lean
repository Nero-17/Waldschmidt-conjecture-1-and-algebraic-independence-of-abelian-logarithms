import Q484.TraceNext.Split.BasisFinal
import Q484.SignedFull.SplitLocalized

namespace Q484.TraceNext.Split
open Q484.Upper Q484.TraceFull Q484.Smooth Q484.Compression Q484.Corners Q484.Scales
open Q484.CompareFull Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192

theorem actualVolumeTarget {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    (k d power : ℕ) {c z : ℝ} (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hz : 10*c ≤ z) :
    ∀ᶠ i in atTop,
    let m := M i
    ∀ {E K Cside C : ℝ} {target : Option ℝ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ}
    {Ξ F : Type} [Field F] {τ : F →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
    {H b N s : ℕ} {δ : ℝ},
    Q484.CompareFull.Split.LocalizedLetters (D i) E target power K Cside C S g direction τ I letters H b N s →
    δ ≤ 1 → ∀ j, ‖direction j‖ + δ ≤ (2:ℝ)^(smoothR m^c) := by
  filter_upwards [basisFinal hm hd hr hl k d power hc hz] with i basis
  intro m E K Cside C target S g direction Ξ F _ τ I _ _ letters H b N s δ localData hδ
  apply localData (fun _ _ _ _ _ _ _ _ => ∀ j, ‖direction j‖ + δ ≤ (2:ℝ)^(smoothR m^c))
  intro R α a₀ n J J₀ N' count β k' G _ _ _ _ _ signs P W₀ P₁ F₁ I₁ Y₁ T₁ X₀
    κ letters' Z hi shift reg M₀ D' hDM h he hd₀ hM hD
  obtain ⟨_,_,_,_,_,_,_,_,ht,_⟩ := basis h hd₀ 0 0 δ M₀ D'
    (Nat.zero_le _) (by simp; positivity) hδ hM hD
  rw [he] at ht
  intros
  exact ht _

#print axioms actualVolumeTarget
end Q484.TraceNext.Split

