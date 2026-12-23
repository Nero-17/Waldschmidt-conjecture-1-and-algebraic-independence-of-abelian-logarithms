import JActualAppZeroSum
import JActualAppStepPrice
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical

theorem recovery064_four_step (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : Fin 4 → ℝ × ℝ) (D : Fin 4 → Type) [∀ i, Fintype (D i)]
    (V W : (∀ i, D i) → ℂ) (budget ℓ U : ℝ)
    (hu : 1 ≤ U) (hl : 0 ≤ ℓ)
    (hm : f.cost (Fin 4) p D V ≤ budget)
    (hc : f.cost (Fin 4) p D W ≤ budget - 350*ℓ*logb 2 U) :
    let a := f.cost (Fin 4) p (fun i => i ∈ (Set.univ : Set (Fin 4)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))
    (0 < a → f.cost (Fin 4) p D (V+W) ≤ a * logb 2
      ((2:ℝ)^(f.cost (Fin 4) p D V/a) + (2:ℝ)^(f.cost (Fin 4) p D W/a))) ∧
    (a = 0 → f.cost (Fin 4) p D (V+W) - budget ≤ 0) ∧
    (0 < a → f.cost (Fin 4) p D (V+W) - budget ≤
      a * logb 2 (1+(2:ℝ)^(-350*ℓ*logb 2 U/a))) := by
  intro a
  have hp := actualPositiveSum29 f hf p D V W
  exact ⟨hp, actualStepPrice29 a _ _ (f.cost (Fin 4) p D (V+W)) budget ℓ U
    hu hl hm hc (actualZeroSum29 f hf p D V W) hp⟩

theorem recovery064_cancel (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : Fin 4 → ℝ × ℝ) (D : Fin 4 → Type) [∀ i, Fintype (D i)]
    (V W : (∀ i, D i) → ℂ) (h : V + W = 0) :
    f.cost (Fin 4) p D (V+W) = 0 := by
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨H,t,hn⟩ := net.normal f hf (Fin 4) p
  rw [actualImageLog29 f hf p H t hn D (V+W), h, H.zero]
  simp [logb]
end Q484.Spectral
