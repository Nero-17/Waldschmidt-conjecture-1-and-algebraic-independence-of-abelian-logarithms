import Q484.Unnumbered20.BoundaryPaperN6

namespace Q484.Unnumbered20
open Q484.Spectral

/-- One extension supplies every input placement, including repeated auxiliary sites. -/
theorem u28_common_restriction (T : ImageTarget) (extend : T.kirszbraun)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ) (y : S → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) :
    ∃ f : ℝ × ℝ → T.Y, (∀ i, f (x i) = y i) ∧
      ∀ (I J : Type) (p : I → ℝ × ℝ) (q : J → ℝ × ℝ) (i : I) (j : J),
        T.dist ((f ∘ p) i) ((f ∘ q) j) ≤ cartesianLength (p i) (q j) := by
  obtain ⟨f, hf, bound⟩ := @extend S _ x y short
  exact ⟨f, fun i => congrFun hf i, fun _ _ p q i j => bound (p i) (q j)⟩

/-- Restrict the common placement to a network and recover all its output sites. -/
theorem u28_network_restriction (T : ImageTarget) (extend : T.kirszbraun)
    {S V : Type} [Fintype S] (p : V → ℝ × ℝ) (output : S → V) (y : S → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤
      cartesianLength (p (output i)) (p (output j))) :
    ∃ z : V → T.Y, z ∘ output = y ∧
      ∀ i j, T.dist (z i) (z j) ≤ cartesianLength (p i) (p j) := by
  obtain ⟨f, hf, bound⟩ := u28_common_restriction T extend (p ∘ output) y short
  exact ⟨f ∘ p, funext hf, bound V V p p⟩

end Q484.Unnumbered20
