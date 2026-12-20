import Q484.Unnumbered.AppBConfigurationJoinN7
import Q484.Unnumbered.AppBTraceNetworkN8
import Q484.Unnumbered.AppBEventualLoadedN8
namespace Q484.Unnumbered
open Real Filter Asymptotics
open scoped Classical
theorem appBWordRankN8 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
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
    (runs : ∃ᶠ i in l, ∃ (D : PinsActualN7)
      (rows : ∀ v, ControllerRows ((h i)^2) (D.Legal v))
      (states : ∀ v, Fintype (rows v).State)
      (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
        (Fin (rows v).slots → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
      (width : ℕ) (hw : width ≤ m i)
      (encode : Option D.V → Fin width → Bool),
      Function.Injective encode ∧
      Z i (controllerPadN6 code) =
        (∑ s, selectorWeightN7 (decodeCanonicalN7 (fixedSelectorN7 hw ∘ encode))
          ((D.plan rows network).finiteOutputN7 (controllerPadN6 code)) s) ∧
      F i (controllerPadN6 code) =
        ∑ v : D.V, (2 : ℝ) ^ D.weight v •
          ∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 (controllerPadN6 code) a},
            network v a.val.2.2.2.1 a.val.2.2.2.2) : False := by
  refine appBConfigurationJoinN7 h E B hh r hr he k K hb hd hΔ Z W m lam hE e c K'
    gap heE floor hl first F mass err little price data ?_
  apply (runs.and_eventually (PinsActualN7.eventualProgramFitsN8 hh code)).mono
  rintro i ⟨⟨D,rows,states,network,width,hw,encode,inj,hZ,hF⟩,hc⟩
  letI : ∀ v, Fintype (rows v).State := states
  refine ⟨code,D.plan rows network,D.pairs rows network,states,hc,?_,
    hF.trans (D.actualTraceNetworkRawN8 rows network _)⟩
  letI : ∀ v : (D.plan rows network).V, Fintype ((D.plan rows network).rows v).State := states
  rw [hZ, (D.plan rows network).configuration_eqN7 (D.pairs rows network),
    ← D.total rows network (controllerPadN6 code)]
  apply selectorSumN7
  intro t
  have hi := (fixedSelectorN7_injective hw).comp inj
  exact ⟨_, (decodeCanonical_iffN7 _ hi _ t).mpr rfl,
    fun b hb => ((decodeCanonical_iffN7 _ hi b t).mp hb).symm⟩

#print axioms appBWordRankN8
end Q484.Unnumbered
