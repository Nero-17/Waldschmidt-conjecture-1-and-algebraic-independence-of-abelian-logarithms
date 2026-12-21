import Q484.Main.JointLogarithmsRank25

namespace Q484.Spectral
open Q484.Tensor

def geodesic25 (T : ImageTarget) (u v : T.Y) (f : ℝ → T.Y) : Prop :=
  f 0 = u ∧ f 1 = v ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    T.dist (f s) (f t) = |s-t| * T.dist u v

def geodesics25 (T : ImageTarget) : Prop :=
  ∀ u v : T.Y, ∃ f, geodesic25 T u v f

/-- The complete geodesic extension in ATG Prop. 3.3, restricted to
complete input spaces. We use only the prices of nonzero tensors. -/
def atg33Placement25 : Prop :=
  ∀ T ∈ n6CompleteTargets, PositivePlacementData T →
    ∃ U : ImageTarget, PositivePlacementData U ∧
      (∃ _m : MetricSpace U.Y, CompleteSpace U.Y ∧ ∀ a b, U.dist a b = dist a b) ∧
      geodesics25 U ∧ ∃ e : T.Y → U.Y,
        ∀ (S : Type) [Fintype S] (q : S → T.Y)
          (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          U.cost S (e ∘ q) D V = T.cost S q D V

/-- ATG Thm. 3.4, in coordinates with the comparison vertex at the origin. -/
def atg34Comparison25 : Prop :=
  ∀ U ∈ n6CompleteTargets, PositivePlacementData U → geodesics25 U →
    ∀ u v : U.Y, ∀ f, geodesic25 U u v f → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ a : U.Y, ∃ x y z r : ℝ,
        U.dist u a ^ 2 = x^2+y^2 ∧ U.dist v a ^ 2 = z^2+r^2 ∧
        U.dist u v ^ 2 = (x-z)^2+(y-r)^2 ∧
        U.dist (f t) a ^ 2 ≤ ((1-t)*x+t*z)^2+((1-t)*y+t*r)^2

theorem catOfTriangle25 (comparison : atg34Comparison25)
    (U : ImageTarget) (h : U ∈ n6CompleteTargets) (segments : geodesics25 U) :
    U ∈ n6CatTargets := by
  have triangles := comparison U h (n6CompleteData U h).full segments
  obtain ⟨ordinary, m, complete, point, metric⟩ := h
  letI : MetricSpace U.Y := m
  refine ⟨ordinary, m, complete, point, metric, ?_⟩
  intro u v t ht ht'
  obtain ⟨f, hf⟩ := segments u v
  refine ⟨f t, ?_⟩
  intro a
  obtain ⟨x,y,z,r,hu,hv,huv,hw⟩ := triangles u v f hf t ⟨ht,ht'⟩ a
  rw [← metric, ← metric, ← metric, ← metric]
  exact hw.trans_eq (by rw [hu,hv,huv]; ring)

theorem extensionFromATG25 (extension : atg33Placement25)
    (comparison : atg34Comparison25) : n7PositiveExtension := by
  intro T h
  obtain ⟨U, prices, ⟨m, complete, metric⟩, segments, e, preserves⟩ :=
    extension T h (n6CompleteData T h).full
  obtain ⟨_,_,⟨a⟩,_⟩ := h.2
  have ordinary : U.ordinary := by
    apply prices.ordinary
    intro S _ _
    obtain ⟨Q,_⟩ := h.1.normal S (fun _ => a)
    exact ⟨Q⟩
  have member : U ∈ n6CompleteTargets := ⟨ordinary,m,complete,⟨e a⟩,metric⟩
  refine ⟨U,catOfTriangle25 comparison U member segments,e,?_⟩
  intro S _ q _ D _ V hv _
  exact preserves S q D V hv

#print axioms extensionFromATG25
end Q484.Spectral

