import Q484.Unnumbered20.NormalStationUpper
import Q484.Spectral.SignedAssignedBound
import Q484.Tensor.AssignedChain

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper
open Real Polynomial
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

/-- The packing precedes all node, sign and scalar choices. -/
theorem u29_normal_signed_assigned_price {I H : Type} [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] {A s d U : ℕ} (t : ℕ)
    (packed : PackedWidths A (Fintype.card I) (Fintype.card H) s d U)
    (hs : 0 < s) (hu : 40 ≤ (U:ℝ)) (hsU : (s:ℝ) ≤ U)
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    {f : ProbeImage} (hf : targetImages targets f)
    (G : OrdinarySystem (ChainSites s)) (a : ℝ)
    (normal : ProbeNormal f.cost (chainPosition s U) G a) (ha : 0 < a) :
    let width := ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹⌋₊
    ∃ (r : ℕ) (c h : ℝ), 0 < r ∧ c ≤ (U:ℝ) ∧ 0 ≤ c ∧ 0 ≤ h ∧
      c + h ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (s:ℝ) - 2*h ∧
      (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2) ∧
      (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2) ∧
      (width : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
        Fintype.card (Fin (packingBound A r s) × H) * ((U:ℝ)^500)⁻¹ ∧
      let base := (t:ℝ) * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val
      ∀ (ρ : ℕ), ρ ≤ width →
      ∀ (blocks : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
        (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
        (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
        (q : GaussianInt[X])
        (L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
        (R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
        (N : ℕ) (z : ℂ), z ≠ 0 → ∀ (sign : Bool) (lam : ℂ),
        G.value (siteBasis s d t)
          (lam • signedEvaluation (assignedChain blocks P Q q L R) N z sign) ≤
            exp (base * log 2 / a) := by
  intro width
  obtain ⟨r,c,h,hr,hc,hc₀,hh₀,vol,gap,card,aux,rank⟩ :=
    packedStationBounds (I := I) (H := H) packed
  refine ⟨r,c,h,hr,hc,hc₀,hh₀,vol,gap,card,aux,rank,?_⟩
  intro base ρ hρ blocks P Q q L R N z hz sign lam
  have hrank : (ρ:ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * ((U:ℝ)^500)⁻¹ :=
    (Nat.cast_le.mpr hρ).trans rank
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds hs
    (le_trans (by norm_num : (8:ℝ) ≤ 40) hu) hsU
  have hb : 0 ≤ base := edgeExpense_nonneg (t := t) hc₀ hh₀ hend hmono
  let sums := fun n : ℕ => G.siteSum (fun i => Fin n → siteBasis s d t i)
    (Fin (n * (t*s*((r-1)^2)) + 1))
  refine (G.scalar (siteBasis s d t) lam _).trans ?_
  rw [assignedChain_eq]
  refine signedAssignedBound (t := t) hr a base ha hb
    (G.value (siteBasis s d t)) (G.nonneg _)
    (fun n => G.value (fun i => Fin n → siteBasis s d t i))
    (fun n => (sums n).ψ) (G.power _) (fun n => (sums n).mono)
    (fun n => (sums n).add) (fun n => (sums n).nonneg) (fun n => (sums n).scalar)
    (G.mono _ _) q N 0 0 0 0 sign z hz (stationAtBit blocks) (stationAtBit P)
    (stationAtBit Q) R L (assignedStation_bit blocks P Q) ?_
  intro M D R' L' bit low
  let V : SiteTensor s d t := chainOutput (fun w j =>
    Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ) (M w j) + D w j) R' L'
  have price := normal_station_original ord hf normal V hb
    (fun _ _ full pos => normal_station_chain hs hu hsU ord ext terminal hf full pos
      c h hc₀ hh₀ hc card aux hrank M D R' L' bit low)
  rcases (G.nonneg (siteBasis s d t) V).eq_or_lt with zero | pos
  · exact zero.ge.trans (exp_pos _).le
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ h2, mul_comm a] at price
  rw [← log_le_log_iff pos (exp_pos _), log_exp]
  exact (le_div_iff₀ ha).mpr price

#print axioms u29_normal_signed_assigned_price
end Q484.Unnumbered20
