import Q484.MovingCompare.FullScale
import Q484.Stopping.NodeMatrix
import Q484.Stopping.JointGridInput
import Q484.Stopping.TargetDirectionValue
import Q484.FourierCut.GridShiftPhase

namespace Q484.MovingCompare
open Filter Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners
open Q484.Readout Q484.Main Q484.FourierCut
open scoped Classical Fin.CommRing
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem eventual_marked_orbit_transform_basis {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀)
    {k d₀ : ℕ} (hk : 0 < k) (hd₀ : 2 ≤ d₀) :
    ∀ᶠ i in atTop,
    let m₀ := M i
    let N := m₀^k
    let β := Fin ⌈X m₀^3⌉₊
    ∀ {d m : ℕ} [NeZero N]
      (M₀ : Matrix (Fin d) (Fin d) ℂ) (origin : (Fin k → Fin d) → ℂ),
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let κ := Fin k → Fin d
    let F := ↥full → Multiplicative (κ → ZMod N)
    let B := (2:ℝ)^((m₀:ℝ)*smoothR m₀^(d₀-1))
    let H := fun _ : Fin k => M₀
    let h := origin
    ∀ (coord : Fin m ≃ ↥full × κ) (S : AddSubgroup (κ → ZMod N)) [Fintype S],
      sampledBounds (globalFullTransform H h) m₀ k N S →
    ∃ (f : (Fin m → Fin N) ↪ F) (A : Matrix (↥full → Fin m₀ × Multiplicative S) F ℂ)
      (D : Matrix F (↥full → Fin m₀ × Multiplicative S) ℂ),
      D * A = 1 ∧
      (∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * globalLabelValue S coord r (y r).2 p).val / N) *
        characterJet m₀ (∑ p, ((i p).val : ℂ) *
          globalDirectionValue H h (Equiv.refl κ) coord r p) (y r).1) ∧
      (∀ y i, ‖A y i‖ ≤ B) ∧ (∀ i y, ‖D i y‖ ≤ B) := by
  filter_upwards [node_matrix scale hk, full_scale scale k,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hm hf hr
  intro m₀ N β d m nz M₀ origin full κ F B H h coord S _ hs
  have hcard : Fintype.card ↥full ≤ auxU k m₀ := by
    simpa only [full, collapsedFull, Fintype.card_coe, Finset.card_map, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, β] using hf.2.1
  change 1 ≤ smoothR m₀ at hr
  have hb : Real.exp (((k:ℝ)+6)*m₀*Real.log m₀) ^ Fintype.card ↥full ≤ B :=
    (hm _ hcard).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega : 1 ≤ d₀-1))
        (Nat.cast_nonneg m₀)))
  let v := globalFullTransform H h
  obtain ⟨D,hda,_,ha,hd,hA⟩ := joint_grid_input S v hs coord.toEmbedding
  refine ⟨jointFrequency coord.toEmbedding,
    jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode v) m₀),
    D,hda,?_,fun y j => (ha y j).trans hb,fun j y => (hd j y).trans hb⟩
  exact hA
#print axioms eventual_marked_orbit_transform_basis
end Q484.MovingCompare
