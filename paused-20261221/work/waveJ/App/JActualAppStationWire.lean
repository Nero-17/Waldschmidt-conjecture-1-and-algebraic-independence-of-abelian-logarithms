import JActualAppFourSite
import JActualAppStepPrice
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

open scoped Classical
noncomputable def fourPrice29 (f : ProbeImage) (x y : ℝ × ℝ) : ℝ :=
  f.cost (Fin 4) ![x,y,(x.1,0),(y.1,0)]
    (fun i => i ∈ (Set.univ : Set (Fin 4)) → ZMod 2) (fullDiagonal Set.univ (ZMod 2))

theorem fourPriceNonnegative29 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (x y : ℝ × ℝ) : 0 ≤ fourPrice29 f x y := by
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,t,hn⟩ := net.normal f hf (Fin 4) ![x,y,(x.1,0),(y.1,0)]
  let D := fun i : Fin 4 => i ∈ (Set.univ : Set (Fin 4)) → ZMod 2
  have h := Q.pullback_le (D := fun _ => Unit) (E := D)
    (fun _ _ _ => (0 : ZMod 2)) (fullDiagonal Set.univ (ZMod 2))
  have he : (fun _ : ∀ _ : Fin 4, Unit =>
      fullDiagonal (Set.univ : Set (Fin 4)) (ZMod 2) (fun _ _ => 0)) = fun _ => (1:ℂ) := by
    funext _
    exact ite_eq_left ⟨0, fun _ _ => rfl⟩
  change Q.value (fun _ => Unit) (fun _ => fullDiagonal (Set.univ : Set (Fin 4))
    (ZMod 2) (fun _ _ => 0)) ≤ _ at h
  rw [he, Q.unit 1 one_ne_zero] at h
  unfold fourPrice29
  rw [hn.value _ _ (fullDiagonal_ne_zero Set.univ (ZMod 2))]
  exact mul_nonneg hn.nonneg (div_nonneg (log_nonneg h) (log_nonneg (by norm_num)))

theorem actualStationWire29 {ι : Type} (s : Finset ι)
    (x y : ι → ℝ × ℝ) (ℓ : ι → ℝ) (η U w t γ C : ℝ)
    (hU : 1 ≤ U) (hη : ∀ i ∈ s, 2*η ≤ ℓ i)
    (left : ∀ i ∈ s, |(x i).2| ≤ η) (right : ∀ i ∈ s, |(y i).2| ≤ η)
    (step : ∀ i ∈ s, cartesianLength (x i) (y i) ≤ ℓ i)
    (length : ∑ i ∈ s, ℓ i ≤ U)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (main correction price budget : ι → ℝ) (total overhead : ℝ)
    (hm : ∀ i ∈ s, main i ≤ budget i)
    (hc : ∀ i ∈ s, correction i ≤ budget i - 350*ℓ i*logb 2 U)
    (zero : ∀ i ∈ s, fourPrice29 f (x i) (y i) = 0 → price i ≤ max (main i) (correction i))
    (positive : ∀ i ∈ s, let a := fourPrice29 f (x i) (y i)
      0 < a → price i ≤ a*logb 2 ((2:ℝ)^(main i/a) + (2:ℝ)^(correction i/a)))
    (contract : total ≤ overhead + ∑ i ∈ s, price i)
    (wire : overhead + ∑ i ∈ s, budget i ≤ w-t*γ/2+C*U) :
    total ≤ w-t*γ/2+(C+2)*U := by
  have splitPrice (i : ι) (hi : i ∈ s) :=
    actualStepPrice29 _ _ _ _ _ _ U hU
      ((show 0 ≤ cartesianLength (x i) (y i) from Real.sqrt_nonneg _).trans (step i hi))
      (hm i hi) (hc i hi) (zero i hi) (positive i hi)
  exact actualStationCost29 s x y ℓ η U w t γ C hU hη left right step length f
    (fun i => fourPrice29 f (x i) (y i)) (fun i => price i-budget i) total
    (fun i _ => fourPriceNonnegative29 f hf (x i) (y i))
    (fun i _ => actualFourSiteScale29 f hf ![x i,y i,((x i).1,0),((y i).1,0)])
    (fun i hi => (splitPrice i hi).1) (fun i hi => (splitPrice i hi).2)
    (actualStepSum29 s price budget total overhead w t γ C U contract wire)

#print axioms actualStationWire29
end Q484.Spectral
