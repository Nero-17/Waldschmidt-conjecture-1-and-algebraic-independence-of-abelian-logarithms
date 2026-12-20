import Q484.Unnumbered.AppBConfigurationJoinN7
import Q484.Unnumbered.AppBMachineN6

namespace Q484.Unnumbered
open Real Filter Asymptotics
open scoped Classical
theorem appBSelfWord23 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ Δ : ℝ} (hd : 0 < δ) (hΔ : 0 < Δ)
    (Z W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (m lam : ι → ℕ) (hE : Tendsto E l atTop)
    (e : ι → ℕ) (c K' : ℕ) (gap : 20*c < K') (heE : (fun i => (e i : ℝ)) =O[l] (fun i => (E i : ℝ))) (floor : ∀ᶠ i in l, m i = e i * h i ^ (20*c) / h i ^ K')
    (hl : ∀ᶠ i in l, Δ * lam i < δ * E i / 4)
    (first : ∀ᶠ i in l, ∀ u : (Fin (h i ^ 2) → Bool), ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → ∃ terms : ℕ, 0 < terms ∧ terms < 2^(m i + 1 + lam i) ∧
        sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E i : ℝ) - δ * E i + Δ * Real.logb 2 terms))
    (F : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (mass err : ι → ℝ) (little : err =o[l] (fun i => appBTailLoadN6 (mass i) (lam i)))
    (price : ∀ᶠ i in l, 0 < (lam i:ℝ) ∧ (lam i:ℝ) < (E i:ℝ)/100 ∧ (lam i:ℝ) ≤ 256 * mass i)
    (data : ∀ᶠ i in l, ∀ u : (Fin (h i^2) → Bool), ∀ x y,
      CompressedPathsN6 (E i) (appBTailLoadN6 (mass i) (lam i)) (err i) (F i u x y) (W i u x y))
    (code : List Bool)
    (runs : ∃ᶠ i in l, ∃ P : ControllerPlan ((h i)^2) (2^(E i)),
      Z i (controllerPadN6 code) =
        (∑ s, P.output (controllerCopyN6 (controllerPadN6 code) ((h i)^2)) s) ∧
      F i (controllerPadN6 code) = ∑ v, ∑ q, P.term v q) : False := by
  let U := fun i => Fin (h i ^ 2) → Bool
  refine appBRealDirectN6 h E B hh r hr he k K hb hd U (fun i u => controllerCopyN6 u ((h i)^2)) Z W
    (appBPriceFirstN6 E B hd hΔ m lam hE (appBTimeFloorN6 h e E m gap hh heE floor) hl U Z W first) F
    (appBSecondN6 E U F W (appBCeilTailN6 E U F W (fun i => (lam i:ℝ)) mass err little price data)) ?_
  exact runs.mono fun _ run => ⟨controllerPadN6 code, run⟩

#print axioms appBSelfWord23
end Q484.Unnumbered
