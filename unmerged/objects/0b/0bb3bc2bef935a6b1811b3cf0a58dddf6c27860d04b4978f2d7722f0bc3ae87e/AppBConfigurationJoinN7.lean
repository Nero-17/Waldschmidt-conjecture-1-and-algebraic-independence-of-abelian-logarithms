import Q484.Unnumbered.ControllerConfigurationN7
import Q484.Unnumbered.AppBRawPairN7
import Q484.Unnumbered.AppBTimeFloorN6
import Q484.Unnumbered.AppBPriceFirstN6
import Q484.Unnumbered.AppBCeilTailN6
import Q484.Unnumbered.AppBPriceCapN6
import Q484.Unnumbered.AppBPinnedN6
namespace Q484.Unnumbered
open Real Filter Asymptotics
open scoped Classical
theorem appBConfigurationJoinN7 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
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


    (runs : ∃ᶠ i in l, ∃ (code : List Bool)
      (P : ControllerPlan (h i ^ 2) (2^(E i))) (D : ValidPairsN6 P)
      (_inst : ∀ v, Fintype (P.rows v).State),
      code.length ≤ h i ^ 2 ∧
      Z i (controllerPadN6 code) =
        @ControllerPlan.configurationSumN7 _ _ P _inst
          (controllerCopyN6 (controllerPadN6 code) (h i ^ 2)) ∧
      F i (controllerPadN6 code) = D.rawPairSumN7) : False := by
  let U := fun i => Fin (h i ^ 2) → Bool
  refine appBRealDirectN6 h E B hh r hr he k K hb hd U (fun _ u => u) Z W
    (appBPriceFirstN6 E B hd hΔ m lam hE (appBTimeFloorN6 h e E m gap hh heE floor) hl U Z W first) F
    (appBSecondN6 E U F W (appBCeilTailN6 E U F W (fun i => (lam i:ℝ)) mass err little price data)) ?_
  apply runs.mono

  rintro i ⟨code,P,D,inst,_,hz,hf⟩
  letI : ∀ v, Fintype (P.rows v).State := inst
  refine ⟨controllerPadN6 code,P,?_,hf.trans (D.rawPairSum_eqN7.trans D.terms)⟩
  rw [hz, P.configuration_eqN7 D, D.rawPairSum_eqN7, D.terms, P.total]
#print axioms appBConfigurationJoinN7
end Q484.Unnumbered
