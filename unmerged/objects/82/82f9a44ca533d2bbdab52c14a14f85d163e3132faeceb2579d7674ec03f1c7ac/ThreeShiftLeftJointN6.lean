import Q484.MixedFull.DeletedRows
import Q484.ChartPhysical.DivisionLeft
import Q484.MixedSlots.ThreeShiftLargeN6
import Q484.OneEquation.PhysicalRowCosts

namespace Q484.MixedSlots
open Q484.Mixed Q484.Local
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true

variable {k d m : ℕ}






open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Filter
theorem threeShiftLeftJointN6 {F : Type} [Field F] [NumberField F] [NeZero (m^k)]
    (σ : F →ₐ[ℚ] ℂ) (ζ : F) (Y₀ : Matrix (Fin d) (Fin d) ℂ) (T : ℝ)
    (values : ((Fin k × (Fin ⌈(X m)^3⌉₊))) × BoundedFrequency d m → (Multiplicative (Fin d → ZMod (m^k))) → (Fin d → ℕ) → F)
    (bad : ℕ)
    (good : ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : ((Fin k × (Fin ⌈(X m)^3⌉₊)))) (w : BoundedFrequency d m), ∃ rows : Finset ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))),
      rows.card ≤ bad ∧ ∀ i ∉ rows, ∀ j,
      ‖((productJet (jetOrder m) (values (r,w))).map σ.toRingHom) i j - (frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun _ => Y₀.transpose) (jetOrder m) r w) i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T))) :
    ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : ((Fin k × (Fin ⌈(X m)^3⌉₊)))) (w : BoundedFrequency d m), ∃ L' E' : Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ,
      (productJet (jetOrder m) (values (r,w))).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun _ => Y₀.transpose) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)) := by
  intro χ hχ r w
  obtain ⟨rows,hcard,hgood⟩ := good χ hχ r w
  let actual := productJet (jetOrder m) (values (r,w))
  let ideal := frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun _ => Y₀.transpose) (jetOrder m) r w
  obtain ⟨original,hrank,herr⟩ := deleted_rows σ.toRingHom actual ideal rows
    (show (0:ℝ) ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)) by positivity) hgood
  refine ⟨actual.map σ.toRingHom - original, original - ideal, ?_, hrank.trans hcard, herr⟩
  change actual.map σ.toRingHom = ideal + (actual.map σ.toRingHom - original) + (original - ideal)
  rw [add_comm ideal, add_assoc, add_sub_cancel, sub_add_cancel]
#print axioms threeShiftLeftJointN6
end Q484.MixedSlots




