import Q484Recovery059
import Q484.Unnumbered20.OriginalShared
import Q484.Spectral.IncidentSupport
import Q484.Unnumbered.AppBScaleInputN7
import Q484.Unnumbered.AppBChain
import U29UniformRhoDecay
import U29StationSavingBudget
import Q484.Spectral.StationDiameter
import Q484.Upper.PhysicalCard

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Q484.Criterion Q484.OneEquation Real
open Q484.Unnumbered Q484.Scales Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem physicalLogCap (n e : ℕ) (h : n ≤ 2^e) :
    log n / log 2 ≤ (e:ℝ) := by
  rw [Real.log_div_log]
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,Real.logb_zero]
    exact Nat.cast_nonneg _
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc : (n:ℝ) ≤ (2:ℝ)^e := by exact_mod_cast h
  have hb : (1:ℝ) < 2 := by norm_num
  have hx := Real.logb_le_logb_of_le hb hp hc
  rwa [Real.logb_pow,Real.logb_self_eq_one hb,mul_one] at hx

private theorem physicalDiameterCap {s d stage : ℕ} (hs : 0 < s)
    (hsize : s ≤ stage) (hd : d ≤ 2^stage) (hu : 40 ≤ (stage:ℝ)) :
    siteDiameter (chainPosition s (stage:ℝ)) *
      (log (Fintype.card (ChainEntries s d (stage^100))) / log 2) ≤
        10*(stage:ℝ)^101 := by
  unfold siteDiameter
  rw [stationDiameter hs hu (by exact_mod_cast hsize),one_mul]
  apply (physicalLogCap _ _ (physicalChainCard (stage^100) hsize hd)).trans
  push_cast
  calc
    _ = 5*(stage:ℝ)^101 := by rw [show (101:ℕ) = 1+100 by decide,pow_add,pow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem u29_image_station_contradiction {m D : ℕ → ℕ} (paper : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let stage := auxU k (m i)
    let U := (stage:ℝ)
    let t := stage^100
    let q := upperQ a (m i) (D i)
    ∀ (targets : Set ImageTarget), (∀ T ∈ targets, T.ordinary) →
      (∀ T ∈ targets, T.kirszbraun) → fixedTerminalFlux targets →
    ∀ (s d cardF cardL : ℕ), 0 < s → s ≤ stage → 0 < d → d ≤ 2^stage →
      40 ≤ U → cardF+cardL+cardF ≤ stage →
      ∀ Zfinal G : StationStreams s d t → ℝ,
      (∀ x, ∃ n : ℤ, Zfinal x = (n:ℝ)/2^(m i)) →
      (∀ x, ∃ n : ℤ, G x = 2^q*(n:ℝ)) →
      let ref := identityPower s d t ∘ streamEntries s d t
      let γ := (sqrt (1+4*((U^20)⁻¹)^2)-1)/2
      let w := ∑ b : SharedEdge s t, (log (Fintype.card (edgeAlphabet d b)) / log 2) *
        Q484.Tensor.δ (chainPosition s U '' edgeSupport b)
      let M := w - (t:ℝ)*γ/2 + 3*((103:ℝ)+cardF+cardL+cardF)*U
      frob (ref - Zfinal - G) ≤ (2:ℝ)^(-(U^350)) → 0 ≤ M →
      (∀ f, targetImages targets f →
        f.cost (ChainSites s) (chainPosition s U) (siteBasis s d t)
          (grouped s d t (Zfinal ∘ (streamEntries s d t).symm)) ≤ M) → False := by
  filter_upwards [u29UniformRhoDecay paper hk ha] with i decay
  intro stage U t q targets ord ext terminal s d cardF cardL hs hsize hd hdU hu hc Zfinal G hZ hG ref γ w M herr hM hz
  have hsu : (s:ℝ) ≤ U := by unfold U; exact_mod_cast hsize
  have hc' : (cardF:ℝ)+cardL+cardF ≤ U := by unfold U; exact_mod_cast hc
  let ε := frob (ref - Zfinal - G) / frob (identityPower s d t)
  let ρ := u29UpperRho (m i) q ε
  have hbase := identityPower_frob s d t hd
  have hn : 0 ≤ frob (ref - Zfinal - G) := sqrt_nonneg _
  have he : 0 ≤ ε := div_nonneg hn (zero_le_one.trans hbase)
  have he' : ε ≤ (2:ℝ)^(-(U^350)) := (div_le_self hn hbase).trans herr
  obtain ⟨hr,hr',_,hrU⟩ := decay.2 ε he he'
  have small : ρ * U^101 ≤ 1 :=
    hrU.trans (inv_le_one_of_one_le₀ (show 1 ≤ U by linarith only [hu]))
  let K := 3*((103:ℝ)+cardF+cardL+cardF)
  have h2 : 2 ≤ U := by linarith only [hu]
  have hK : K ≤ U^3 := by
    have hp : 0 ≤ U := by linarith only [hu]
    have hs' : 40*U ≤ U^2 := by nlinarith only [mul_le_mul_of_nonneg_right hu hp]
    have ht : U^2 ≤ U^3 := pow_le_pow_right₀ (by linarith only [hu]) (by decide)
    unfold K
    linarith only [hc',hu,hs',ht]
  have hk10 : 10 ≤ K := by
    unfold K
    linarith only [Nat.cast_nonneg (α := ℝ) cardF,Nat.cast_nonneg (α := ℝ) cardL]
  have ht : (t:ℝ) = U^100 := by unfold t U; rw [Nat.cast_pow]
  have gap : K*U + 3*K < (t:ℝ)*γ/2 :=
    wide_path_gap (U := U) (K := K) (t := (t:ℝ)) (γ := γ) h2 hK ht.ge rfl
  have hg : γ ≤ 1/2 :=
    (u29_station_saving_budget U ρ cardF cardL hu hc' hr hr' small).2.2.2.1
  have length : 1+2*γ ≤ K := by linarith only [hg,hk10]
  let e := streamEntries s d t
  let g := groupLegs s d t
  let Z := (Zfinal ∘ e.symm) ∘ g.symm
  let B := (G ∘ e.symm) ∘ g.symm
  let Y := originalIndicator (@edgeSupport s t) (edgeAlphabet d) (siteBasis s d t)
    (incidentEquiv s d t)
  let E := Y - Z - B
  have gridZ : ∀ x, ∃ a : ℤ, Z x = (a : ℝ) / 2^(m i) :=
    fun x => hZ (e.symm (g.symm x))
  have gridB : ∀ x, ∃ a : ℤ, B x = 2^q * (a : ℝ) :=
    fun x => hG (e.symm (g.symm x))
  have heq : frob E = frob (ref - Zfinal - G) := by
    have eq : (Zfinal ∘ e.symm) ∘ streamEntries s d t = Zfinal := by
      funext x
      simp [e]
    have h := original_shared_error s d t (Zfinal ∘ e.symm) G
    rw [eq] at h
    exact h
  have hy : frob Y = frob (identityPower s d t) := by
    unfold Y
    rw [original_shared_identity,frob_relabel]
  have positive : 0 < frob Y := by
    rw [hy]
    exact zero_lt_one.trans_le (identityPower_frob s d t hd)
  have ratio : frob E / frob Y = ε := by
    apply (div_eq_iff positive.ne').mpr
    unfold ε
    rw [← hy,div_mul_cancel₀ _ positive.ne',heq]
  have card : Fintype.card ((i : ChainSites s) → siteBasis s d t i) =
      Fintype.card (ChainEntries s d t) := Fintype.card_congr g.symm
  have ha : ∀ a : SharedEdge s t, 0 < Fintype.card (edgeAlphabet d a) := by
    rintro ⟨k,_ | i⟩
    · rw [edgeAlphabet_card_none]; exact hd
    · rw [edgeAlphabet_card_some]; norm_num
  have supp : ∀ a : SharedEdge s t, (edgeSupport a).Nontrivial :=
    fun _ => ⟨.inl 0,trivial,.inl 1,trivial,by simp⟩
  have inj := (actualStationWitness29 hs hu hsu).1
  have tree : TreeSpan (chainPosition s U) Set.univ (1+2*γ) :=
    (stationActual059 hs hu hsu).2.2.2
  have price := (appBScaleInputN7 (chainPosition s U) (siteBasis s d t)
    Z targets ord ext M).mp hz
  have bound := uniform_chain_contradiction (chainPosition s U) inj
    (@edgeSupport s t) (edgeAlphabet d) ha supp (siteBasis s d t) (incidentEquiv s d t)
    Z B (m i) q gridZ gridB decay.1 targets ord ext terminal M (1+2*γ) tree hM price
  have enum :
      @Pi.instFintype (ChainSites s) (siteBasis s d t)
        (fun a b => Classical.propDecidable (a = b)) inferInstance (siteBasisFinite s d t) =
      (inferInstance : Fintype ((i : ChainSites s) → siteBasis s d t i)) :=
    Subsingleton.elim _ _
  rw [enum] at bound
  have dim : siteDiameter (chainPosition s U) *
      (log (Fintype.card ((j : ChainSites s) → siteBasis s d t j)) / log 2) ≤ K * U^101 := by
    rw [card]
    exact (physicalDiameterCap hs hsize hdU hu).trans
      (mul_le_mul_of_nonneg_right hk10 (by positivity))
  have actual : u29UpperRho (m i) q (frob E / frob Y) * U^101 ≤ 1 := by
    rw [ratio]
    exact small
  exact bound U K ((t:ℝ)*γ/2) h2 length dim actual le_rfl gap

#print axioms u29_image_station_contradiction
end Q484.Unnumbered20
