import Q484.Spectral.ATGTriangle25
namespace Q484.Spectral
open Q484.Tensor

/- ATG 0a7d702ba75d lines 416–422. Proposition 3.3 supplies one
extension preserving all placements. Theorem 3.4 applies to the
resulting complete geodesic target, with no change of embedding. -/
theorem n1Spectrum_joint (extension : atg33Placement25)
    (comparison : atg34Comparison25) (T : ImageTarget) (h : T ∈ n6CompleteTargets) :
    ∃ U : ImageTarget, U ∈ n6CompleteTargets ∧ geodesics25 U ∧
      U ∈ n6CatTargets ∧ ∃ e : T.Y → U.Y,
        ∀ (S : Type) [Fintype S] (q : S → T.Y)
          (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          U.cost S (e ∘ q) D V = T.cost S q D V := by
  obtain ⟨U,prices,⟨m,complete,metric⟩,segments,e,preserves⟩ :=
    extension T h (n6CompleteData T h).full
  obtain ⟨_,_,⟨a⟩,_⟩ := h.2
  have ordinary : U.ordinary := by
    apply prices.ordinary
    intro S _ _
    obtain ⟨Q,_⟩ := h.1.normal S (fun _ => a)
    exact ⟨Q⟩
  have member : U ∈ n6CompleteTargets := ⟨ordinary,m,complete,⟨e a⟩,metric⟩
  exact ⟨U,member,segments,catOfTriangle25 comparison U member segments,e,preserves⟩

theorem n1Spectrum_extension (extension : atg33Placement25)
    (comparison : atg34Comparison25) : n7PositiveExtension := by
  intro T h
  obtain ⟨U,_,_,cat,e,he⟩ := n1Spectrum_joint extension comparison T h
  refine ⟨U,cat,e,?_⟩
  intro S _ q _ D _ V hv _
  exact he S q D V hv
end Q484.Spectral
