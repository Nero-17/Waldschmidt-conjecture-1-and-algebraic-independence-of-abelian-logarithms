import U29_general
import Q484Recovery059
import Q484.Unnumbered20.OriginalShared
import Q484.Spectral.IncidentSupport

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Q484.Criterion Q484.OneEquation Real
open scoped Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 8192

theorem u29_station_general_application (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25)
    {s d t j q : ℕ} {U M : ℝ}
    (Zfinal G : StationStreams s d t → ℝ)
    (hZ : ∀ x, ∃ a : ℤ, Zfinal x = (a : ℝ) / 2^j)
    (hG : ∀ x, ∃ a : ℤ, G x = 2^q * (a : ℝ))
    (hq : 0 < q) (hd : 0 < d) (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U)
    (hM : 0 ≤ M)
    (hz : geodesicLogBound (chainPosition s U) (siteBasis s d t)
      (grouped s d t (Zfinal ∘ (streamEntries s d t).symm)) M) :
    let ref := identityPower s d t ∘ streamEntries s d t
    let ε := frob (ref - Zfinal - G) / frob (identityPower s d t)
    let ρ := log (1+3*ε) / log 2 + (j : ℝ) / (j + (q : ℝ))
    let γ := (sqrt (1+4*((U^20)⁻¹)^2)-1)/2
    let w := ∑ a : SharedEdge s t, (log (Fintype.card (edgeAlphabet d a)) / log 2) *
      Q484.Tensor.δ (chainPosition s U '' edgeSupport a)
    ρ ≤ 2/3 →
      w ≤ M + ρ * (siteDiameter (chainPosition s U) *
        (log (Fintype.card (ChainEntries s d t)) / log 2)) + (1+2*γ)*patternEntropy ρ := by
  intro ref ε ρ γ w hρ
  let e := streamEntries s d t
  let g := groupLegs s d t
  let Z := (Zfinal ∘ e.symm) ∘ g.symm
  let B := (G ∘ e.symm) ∘ g.symm
  let Y := originalIndicator (@edgeSupport s t) (edgeAlphabet d) (siteBasis s d t)
    (incidentEquiv s d t)
  let E := Y - Z - B
  have split : Y = Z + B + E := by unfold E; abel
  have gridZ : ∀ x, ∃ a : ℤ, Z x = (a : ℝ) / 2^j :=
    fun x => hZ (e.symm (g.symm x))
  have gridB : ∀ x, ∃ a : ℤ, B x = 2^q * (a : ℝ) :=
    fun x => hG (e.symm (g.symm x))
  have he : frob E = frob (ref - Zfinal - G) := by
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
    rw [← hy,div_mul_cancel₀ _ positive.ne',he]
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
  have bound := u29_general extension comparison boundary (chainPosition s U) inj
    (@edgeSupport s t) (edgeAlphabet d) ha supp (siteBasis s d t) (incidentEquiv s d t)
    Z B E split j q hq gridZ gridB (Function.Embedding.refl _) (chainPosition s U)
    (fun _ => rfl) tree hM hz
  -- The abstract theorem enumerates dependent functions using classical
  -- equality on sites. Transport the whole bound at once, so both norms
  -- and the ambient dimension use the station enumeration above.
  have enum :
      @Pi.instFintype (ChainSites s) (siteBasis s d t)
        (fun a b => Classical.propDecidable (a = b)) inferInstance (siteBasisFinite s d t) =
      (inferInstance : Fintype ((i : ChainSites s) → siteBasis s d t i)) :=
    Subsingleton.elim _ _
  rw [enum] at bound
  have hr : log (1+3*(frob E / frob Y)) / log 2 + (j : ℝ) / (j + (q : ℝ)) = ρ := by
    rw [ratio]
  have result := bound (hr.le.trans hρ)
  rw [card] at result
  change w ≤ M + (log (1+3*(frob E / frob Y)) / log 2 + (j : ℝ) / (j + (q : ℝ))) * (siteDiameter (chainPosition s U) *
    (log (Fintype.card (ChainEntries s d t)) / log 2)) + (1+2*γ) *
    patternEntropy (log (1+3*(frob E / frob Y)) / log 2 + (j : ℝ) / (j + (q : ℝ))) at result
  rw [hr] at result
  exact result

#print axioms u29_station_general_application
end Q484.Unnumbered20
