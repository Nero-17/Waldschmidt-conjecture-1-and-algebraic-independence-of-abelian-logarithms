import JActualMilneImageLimit
import JActualMilneFixedScale
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneOrdinaryNormal {S : Type} [Fintype S] [Nontrivial S] (y : S → ℝ × ℝ)
    (f : ProbeImage) (hf : targetImages ordinaryTargets f) : ∃ K d, ProbeNormal f.cost y K d := by
  obtain ⟨T,ht,a,p,hf⟩ := hf
  obtain ⟨K,t,ht0,hval,hplaced⟩ := ht.1.normal S (p ∘ y)
  refine ⟨K,a*t,mul_nonneg hf.positive.le ht0,?_,?_⟩
  · intro D _ U hu
    rw [hf.value,hval D U hu,mul_assoc]
  · intro I _ e D _ U hu
    rw [hf.value,mul_assoc]
    exact congrArg (fun z => a*z) (hplaced I e D U hu)

theorem milneBoundaryLimit (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w M C : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    (samples : ∀ δ : ℝ, ∀ hδ : 0 < δ, ∃ (b : ℕ) (rate cost err : ℕ → ℝ),
      Tendsto rate atTop atTop ∧
      Tendsto (fun R : ℕ => err R / (R : ℝ) ^ (r+2)) atTop (𝓝 0) ∧
      (∀ᶠ R : ℕ in atTop, cost R ≤ (R : ℝ) ^ (r+2) * (M + 2*δ*C) + err R) ∧
      ∀ᶠ R : ℕ in atTop, ∃ hr : 0 < R,
        0 ≤ cost R ∧ MeshBoundarySample (P R) (latticeMeshMap (P R) x origin hr hδ)
          (terminalImage (targetImages ordinaryTargets) Subtype.val)
          (R ^ (r+2)) (b * R ^ (r+3)) (rate R) (cost R)) : w ≤ M := by
  refine milneImageLimit extension comparison boundary flat P x origin i H hi hm (C := C) hw ?_
  intro δ hδ
  letI := sweepMesh_nontrivial_of_injective x origin H.injective hδ
  obtain ⟨b,rate,cost,err,hr,herr,hcost,ev⟩ := samples δ hδ
  refine ⟨b,rate,cost,err,hr,herr,hcost,?_⟩
  filter_upwards [ev] with R hs
  obtain ⟨hR,hc,hsamp⟩ := hs
  refine ⟨hR,hc,meshImageSample_of_boundary (targetImages ordinaryTargets) Subtype.val (P R)
    _ _ _ _ _ (milneOrdinaryNormal Subtype.val) ?_ hc hsamp⟩
  rintro f ⟨T,ht,a,p,hf⟩ D _
  rw [hf.value,ht.1.zero,mul_zero]

end Q484.Spectral
