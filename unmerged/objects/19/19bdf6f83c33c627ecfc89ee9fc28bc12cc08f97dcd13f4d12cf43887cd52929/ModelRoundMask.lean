import Q484.ExtensionsFull.Ready
import Q484.SingleCrystal.SpectralStation
import Q484.MovingCompare.Packing

namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper Q484.Smooth Real
open Q484.ExtensionsFull Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem modelRoundMask {I H T : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ t digits m n N ℓ U : ℕ} {B : ℝ} {Γ : Type*}
    (planar : PlanarInput Γ) (hs : 0 < m*ℓ) (hu : 40 ≤ (U:ℝ)) (hsU : ((m*ℓ : ℕ):ℝ) ≤ U)
    (hwidth : 0 < Fintype.card (sliceData n m N ℓ))
    (pack : Packing (m*ℓ) (Fintype.card (sliceData n m N ℓ)) U A (Fintype.card I) (Fintype.card H) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits) (Y : T → SliceArray n m N ℓ ℂ)
    (h : ∀ k, RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y k)) :
    let family := planar.stations hs hu hsU
    ∃ c aux : ℝ, 0 ≤ c ∧ 0 ≤ aux ∧
    c + aux ≤ ((m*ℓ:ℕ):ℝ) + log (Fintype.card (sliceData n m N ℓ))/log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ ((m*ℓ:ℕ):ℝ) - 2*aux ∧
    let σ := EntryLabels Unit digits B
    let State := Fin A × (I × H)
    let Endpt := EndIndex (m*ℓ) (Fintype.card (sliceData n m N ℓ))
    ∃ mainBlock : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix State State σ,
    ∃ rowFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix State (Fin ρ) σ,
    ∃ colFactor : T → (Fin (m*ℓ) → Fin 2) → ℕ → Matrix (Fin ρ) State σ,
    ∃ rightEnd : T → Matrix State Endpt σ,
    ∃ leftEnd : T → Matrix Endpt State σ,
    ∃ z : σ → ℂ,
    (∀ i b, entryMask i = some b → z i = if b then 1 else 0) ∧
    (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ B) ∧ (∀ i, ‖z i‖ ≤ 2^digits) ∧
    (∀ (k : T) (j : SliceSlot n m N ℓ), 
      ((leftEnd k).map z * gaugeProduct (fun i =>
        (mainBlock k (sliceWord n m N ℓ j) i).map z +
        (rowFactor k (sliceWord n m N ℓ j) i).map z *
        (colFactor k (sliceWord n m N ℓ j) i).map z) (m*ℓ) * (rightEnd k).map z)
        (sliceOutput n m N ℓ j) (sliceInput n m N ℓ j) = Y k j.1 j.2) ∧
    ∀ (b : planeImage family.chain (Fintype.card (sliceData n m N ℓ)) t) k (z : σ → ℂ),
      (∀ i x, entryMask i = some x → z i = if x then 1 else 0) →
      (imageSystem family.chain (Fintype.card (sliceData n m N ℓ)) t b).value (siteBasis (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)
        (chainOutput (fun w i => (mainBlock k w i).map z +
          (rowFactor k w i).map z * (colFactor k w i).map z)
          ((rightEnd k).map z) ((leftEnd k).map z)) ≤
        exp ((t * ∑ i : Fin ((m*ℓ)+1), edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) (U:ℝ)) (U:ℝ) c aux i.val) *
          log 2 / family.scale) := by
  intro family
  letI := planar.inhabitedSystems
  have hu' : 2 ≤ U := by exact_mod_cast (show 2 ≤ (U:ℝ) by linarith)
  obtain ⟨c,aux,r,hr,hc,hi,hh,hrank,hdim,hgap⟩ :=
    pack_budget pack.ha pack.hi pack.hh hwidth hu' pack.hs pack.hc pack.vol pack.gain pack.rank
  have hcost {x : ℝ} {a : ℕ} (ha : 0 < a) (he : (a:ℝ) ≤ exp (x*log 2)) : 0 ≤ x := by
    have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    have h2 := Real.exp_le_exp.mp (show exp 0 ≤ exp (x*log 2) by rw [Real.exp_zero]; exact h1.trans he)
    exact nonneg_of_mul_nonneg_left h2 (Real.log_pos (by norm_num))
  have hpos : 0 < packingBound A r (m*ℓ) := by
    have hcap := (packing_capacity A r (m*ℓ) hr).1
    have ha := pack.ha
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hcap
    omega
  have hc₀ := hcost (Nat.mul_pos hr pack.hi) hi
  have haux₀ := hcost (Nat.mul_pos hpos pack.hh) hh
  refine ⟨c,aux,hc₀,haux₀,hdim,hgap,?_⟩
  obtain ⟨D,P,Q,R,L,z,hm,hz,hz',he,upper⟩ :=
    register_mask (t := t) (I := I) (H := H) (A := A) (ρ := ρ) hr family c aux
      planar.lower planar.tree (family.localExtension_of_supportLaw planar.support)
      (family.wireValues_of_allWires planar.binary) hc hc₀ haux₀
      (by simpa only [Fintype.card_prod,Fintype.card_fin] using hi)
      (by simpa only [Fintype.card_prod,Fintype.card_fin] using hh)
      (by simpa only [Fintype.card_prod,Fintype.card_fin] using hrank)
      budget hC hB hd (fun _ : T => True) Y (fun k _ => h k)
  exact ⟨D,P,Q,R,L,z,hm,hz,hz',fun k j => he k j trivial,upper⟩

end Q484.SingleCrystal
