import Q484.Unnumbered.PlaneExtensionN6

namespace Q484.Unnumbered
open Q484.Spectral

variable {T U V : ImageTarget}

theorem u28_cost_comp (f : T.Y → U.Y) (g : U.Y → V.Y)
    (hf : ∀ a b, U.dist (f a) (f b) = T.dist a b)
    (hg : ∀ a b, V.dist (g a) (g b) = U.dist a b) (a b : T.Y) :
    V.dist ((g ∘ f) a) ((g ∘ f) b) = T.dist a b :=
  (hg (f a) (f b)).trans (hf a b)

theorem u28_plane_extension_comp [MetricSpace T.Y] [CompleteSpace T.Y]
    (metric : ∀ u v, T.dist u v = dist u v) (one : planeOnePoint T.Y)
    (f : T.Y → U.Y) (g : U.Y → V.Y)
    (hf : ∀ a b, U.dist (f a) (f b) = T.dist a b)
    (hg : ∀ a b, V.dist (g a) (g b) = U.dist a b)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ) (y : S → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) :
    ∃ p : ℝ × ℝ → V.Y, p ∘ x = (g ∘ f) ∘ y ∧
      ∀ a b, V.dist (p a) (p b) ≤ cartesianLength a b := by
  obtain ⟨p, hp, h⟩ := planeExtensionN6 T metric one S x y short
  refine ⟨(g ∘ f) ∘ p, ?_, fun a b => ?_⟩
  · exact congrArg (fun k => (g ∘ f) ∘ k) hp
  · exact (u28_cost_comp (T := T) (U := U) (V := V) f g hf hg (p a) (p b)).le.trans (h a b)

end Q484.Unnumbered
