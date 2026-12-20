import Q484.Unnumbered.AppBValidPairsN6
import Q484.Unnumbered.AppBMachineN6
import Q484.Unnumbered.AppBSecondN6
import Q484.Unnumbered.ATGFirstN6
namespace Q484.Unnumbered
open Real Filter Asymptotics
open scoped Classical
theorem appBPinnedN6 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (Z W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : (Fin (h i ^ 2) → Bool), ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (F : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (second : ∀ᶠ i in l, ∀ u : (Fin (h i ^ 2) → Bool), ∀ x y,
      CompressedEntryN6 (E i) (F i u x y) (W i u x y))
    (runs : ∃ᶠ i in l, ∃ (code : List Bool) (P : ControllerPlan (h i ^ 2) (2^(E i)))
        (D : ValidPairsN6 P), code.length ≤ h i ^ 2 ∧
        Z i (controllerPadN6 code) = ∑ s, P.output (controllerCopyN6 (controllerPadN6 code) (h i ^ 2)) s ∧
        F i (controllerPadN6 code) = D.exterior) : False := by
  refine appBRealDirectN6 h E B hh r hr he k K hb hd
    (fun i => Fin (h i ^ 2) → Bool) (fun _ u => u) Z W
    (atgFirstN6 E B (fun i => Fin (h i ^ 2) → Bool) Z W first) F
    (appBSecondN6 E (fun i => Fin (h i ^ 2) → Bool) F W second) ?_
  apply runs.mono
  rintro i ⟨code,P,D,_,execute,compressed⟩
  exact D.self code (Z i) (F i) execute compressed
#print axioms appBPinnedN6
end Q484.Unnumbered

