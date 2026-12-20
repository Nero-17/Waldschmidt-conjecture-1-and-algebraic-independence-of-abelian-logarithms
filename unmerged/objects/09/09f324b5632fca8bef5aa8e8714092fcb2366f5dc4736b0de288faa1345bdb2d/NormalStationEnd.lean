import Q484.Unnumbered20.WidePath
import Q484.Unnumbered20.OriginalShared
import Q484.Unnumbered20.SharedSaving

namespace Q484.Unnumbered20
open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.Criterion Q484.Unnumbered Real
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem normal_station_end {s d t b q : ℕ} {U c h γ K L overhead tol Dhalf : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U) (hd : 0 < d)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (hdim : c + h ≤ (s : ℝ) + log d / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * h)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (tree : TreeSpan (chainPosition s U) Set.univ L)
    (hk : K ≤ U^3) (hl : L ≤ K) (ht : U^100 ≤ (t : ℝ))
    (hcard : siteDiameter (chainPosition s U) *
      (log (Fintype.card (ChainEntries s d t)) / log 2) ≤ K * U^101)
    (hb : 0 < (b : ℝ)) (hq : 0 < q) (hD : 0 < Dhalf) (hbq : (b : ℝ) * Dhalf ≤ q)
    (herr : ((3 / log 2) * tol + Dhalf⁻¹) * U^101 ≤ 1)
    (hover : overhead ≤ K * U)
    (Z : ChainEntries s d t → ℝ) (G : StationStreams s d t → ℝ)
    (hZ : ∀ z, ∃ n : ℤ, Z z = (n : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ n : ℤ, G z = 2 ^ q * (n : ℝ))
    (hr : frob (identityPower s d t ∘ streamEntries s d t - Z ∘ streamEntries s d t - G) ≤ tol) :
    let base := (t : ℝ) * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val
    0 ≤ base + overhead →
    (∀ f, targetImages targets f → ∀ (Q : OrdinarySystem (ChainSites s)) (a : ℝ),
      ProbeNormal f.cost (chainPosition s U) Q a → 0 < a →
      Nonempty (ModelData (∀ i, siteBasis s d t i) (Z ∘ (groupLegs s d t).symm)
        (a * (log (Q.value (siteBasis s d t) (grouped s d t Z)) / log 2)) base overhead)) →
    False := by
  intro base hM models
  have ha : ∀ e : SharedEdge s t, 0 < Fintype.card (edgeAlphabet d e) := by
    rintro ⟨k,_ | i⟩
    · rw [edgeAlphabet_card_none]
      exact hd
    · rw [edgeAlphabet_card_some]
      norm_num
  have hn : ∀ e : SharedEdge s t, (edgeSupport e).Nontrivial := by
    intro e
    exact ⟨.inl 0,trivial,.inl 1,trivial,by simp⟩
  refine uniform_normal_wide (chainPosition s U) (chainPosition_injective hs hu hsU)
    (@edgeSupport s t) (edgeAlphabet d) ha hn (siteBasis s d t) (incidentEquiv s d t)
    (Z ∘ (groupLegs s d t).symm) ((G ∘ (streamEntries s d t).symm) ∘ (groupLegs s d t).symm)
    b q (fun z => hZ _) (fun z => hG _) hq targets ord ext terminal base overhead L tol Dhalf
    tree hM models hb hD hbq U K t γ (by linarith) hk hl ht hg ?_ ?_ herr
    (shared_station_saving hs (by linarith) hsU hg hdim hgap) hover
  · have hcard' (F : Fintype (∀ i, siteBasis s d t i)) :
        siteDiameter (chainPosition s U) *
          (log (@Fintype.card (∀ i, siteBasis s d t i) F) / log 2) ≤ K * U^101 := by
      rw [Subsingleton.elim F (inferInstance : Fintype (∀ i, siteBasis s d t i)),
        ← Fintype.card_congr (groupLegs s d t)]
      exact hcard
    exact hcard' _
  · let Y := originalIndicator (@edgeSupport s t) (edgeAlphabet d) (siteBasis s d t) (incidentEquiv s d t)
    have herror (F : Fintype (∀ i, siteBasis s d t i)) :
        @frob _ F (Y - Z ∘ (groupLegs s d t).symm -
          (G ∘ (streamEntries s d t).symm) ∘ (groupLegs s d t).symm) / @frob _ F Y ≤ tol := by
      have num : @frob _ F (Y - Z ∘ (groupLegs s d t).symm -
          (G ∘ (streamEntries s d t).symm) ∘ (groupLegs s d t).symm) =
          frob (identityPower s d t ∘ streamEntries s d t - Z ∘ streamEntries s d t - G) := by
        unfold Y
        convert original_shared_error s d t Z G using 2 <;> exact Subsingleton.elim _ _
      have den : @frob _ F Y = frob (identityPower s d t) := by
        unfold Y
        rw [original_shared_identity]
        convert frob_relabel (groupLegs s d t).symm (identityPower s d t) using 2 <;>
          exact Subsingleton.elim _ _
      rw [num, den]
      exact (div_le_self (sqrt_nonneg _) (identityPower_frob s d t hd)).trans hr
    exact herror _
#print axioms normal_station_end
end Q484.Unnumbered20



