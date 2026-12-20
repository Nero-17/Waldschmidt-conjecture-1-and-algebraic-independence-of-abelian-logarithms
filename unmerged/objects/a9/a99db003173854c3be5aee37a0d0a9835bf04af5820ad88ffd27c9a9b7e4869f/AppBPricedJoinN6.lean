import Q484.Unnumbered.AppBPriceFirstN6
import Q484.Unnumbered.AppBPriceTailN6
import Q484.Unnumbered.AppBPriceMachineN6
import Q484.Unnumbered.AppBPinnedN6
namespace Q484.Unnumbered
open Real Filter Asymptotics
open scoped Classical
theorem appBPricedJoinN6 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ Δ : ℝ} (hd : 0 < δ) (hΔ : 0 < Δ)
    (Z W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (m lam : ι → ℕ) (hE : Tendsto E l atTop)
    (hm : (fun i => (m i : ℝ)) =o[l] (fun i => (E i : ℝ)))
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
    (X err : ι → ℝ) (little : err =o[l] X)
    (price : ∀ᶠ i in l, (lam i:ℝ) < (E i : ℝ)/100 ∧ (lam i:ℝ) / 512 < X i ∧ X i ≤ (lam i:ℝ) / 256)
    (data : ∀ᶠ i in l, ∀ u : (Fin (h i^2) → Bool), ∀ x y,
      CompressedPathsN6 (E i) (X i) (err i) (F i u x y) (W i u x y))
    (c K' : ℕ)
    (runs : ∃ᶠ i in l, ∃ e D B', Nonempty (AppBPriceMachineN6 (h i) e c K' D B' (m i) (2^(E i)) (Z i) (F i))) : False := by
  let U := fun i => Fin (h i ^ 2) → Bool
  refine appBRealDirectN6 h E B hh r hr he k K hb hd U (fun _ u => u) Z W
    (appBPriceFirstN6 E B hd hΔ m lam hE hm hl U Z W first) F
    (appBSecondN6 E U F W (appBPriceTailN6 E U F W (fun i => (lam i:ℝ)) X err little price data)) ?_
  apply runs.mono
  rintro i ⟨e,D,B',⟨M⟩⟩
  obtain ⟨code,P,V,_,execute,compressed⟩ := M.run
  exact V.self code (Z i) (F i) execute compressed
#print axioms appBPricedJoinN6
end Q484.Unnumbered
