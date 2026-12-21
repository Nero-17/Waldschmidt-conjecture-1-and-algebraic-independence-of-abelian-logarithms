import JActualAppPositiveSum
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical

theorem actualZeroSum29 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : Fin 4 → ℝ × ℝ) (D : Fin 4 → Type) [∀ i, Fintype (D i)]
    (V W : (∀ i, D i) → ℂ)
    (h : f.cost (Fin 4) p (fun i => i ∈ (Set.univ : Set (Fin 4)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) = 0) :
    f.cost (Fin 4) p D (V+W) ≤ max (f.cost (Fin 4) p D V) (f.cost (Fin 4) p D W) := by
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨H,t,hn⟩ := net.normal f hf (Fin 4) p
  have ht := hn.selector h
  have zero (X : (∀ i, D i) → ℂ) : f.cost (Fin 4) p D X = 0 := by
    rw [actualImageLog29 f hf p H t hn D X, ht, zero_mul]
  rw [zero (V+W), zero V, zero W, max_self]

#print axioms actualZeroSum29
end Q484.Spectral
