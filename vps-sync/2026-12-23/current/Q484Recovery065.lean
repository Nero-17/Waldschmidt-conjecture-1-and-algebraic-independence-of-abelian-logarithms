import JActualAppStationWire
import Q484.Tensor.ProbeNormalSelector
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real
open scoped Classical

def StationRealized065 (f : ProbeImage) (x y : ℝ × ℝ) (v : ℝ) : Prop :=
  ∃ (D : Fin 4 → Type) (inst : ∀ i, Fintype (D i)), letI := inst; ∃ T : (∀ i, D i) → ℂ,
    T ≠ 0 ∧ f.cost (Fin 4) ![x,y,(x.1,0),(y.1,0)] D T = v

theorem station_zero065 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (x y : ℝ × ℝ) (hz : fourPrice29 f x y = 0) (v : ℝ)
    (hv : StationRealized065 f x y v) : v = 0 := by
  obtain ⟨D,inst,T,hT,rfl⟩ := hv
  letI : ∀ i, Fintype (D i) := inst
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,t,hn⟩ := net.normal f hf (Fin 4) ![x,y,(x.1,0),(y.1,0)]
  unfold fourPrice29 at hz
  rw [hn.value _ _ (fullDiagonal_ne_zero Set.univ (ZMod 2)),
    probe_univ_diagonal_value, ZMod.card] at hz
  have ht : t = 0 := by
    have hp : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne.symm
    simpa only [Nat.cast_ofNat, div_self hp, mul_one] using hz
  rw [hn.value _ _ hT, ht, zero_mul]
theorem recovery065_four {ι : Type} (s : Finset ι)
    (x y : ι → ℝ × ℝ) (ℓ : ι → ℝ) (η U w t γ C : ℝ)
    (hU : 1 ≤ U) (hη : ∀ i ∈ s, 2*η ≤ ℓ i)
    (left : ∀ i ∈ s, |(x i).2| ≤ η) (right : ∀ i ∈ s, |(y i).2| ≤ η)
    (step : ∀ i ∈ s, cartesianLength (x i) (y i) ≤ ℓ i)
    (length : ∑ i ∈ s, ℓ i ≤ U)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (main correction price budget : ι → ℝ) (total overhead : ℝ)
    (hm : ∀ i ∈ s, main i ≤ budget i)
    (hc : ∀ i ∈ s, correction i ≤ budget i - 350*ℓ i*logb 2 U)
    (realized : ∀ i ∈ s, StationRealized065 f (x i) (y i) (price i) ∧
      StationRealized065 f (x i) (y i) (main i) ∧ StationRealized065 f (x i) (y i) (correction i))
    (positive : ∀ i ∈ s, let a := fourPrice29 f (x i) (y i)
      0 < a → price i ≤ a*logb 2 ((2:ℝ)^(main i/a) + (2:ℝ)^(correction i/a)))
    (contract : total ≤ overhead + ∑ i ∈ s, price i)
    (wire : overhead + ∑ i ∈ s, budget i ≤ w-t*γ/2+C*U) :
    total ≤ w-t*γ/2+(C+2)*U := by
  refine actualStationWire29 s x y ℓ η U w t γ C hU hη left right step length f hf
    main correction price budget total overhead hm hc ?_ positive contract wire
  intro i hi hz
  obtain ⟨p,m,r⟩ := realized i hi
  have h := station_zero065 f hf (x i) (y i) hz
  rw [h _ p, h _ m, h _ r, max_self]
end Q484.Spectral
