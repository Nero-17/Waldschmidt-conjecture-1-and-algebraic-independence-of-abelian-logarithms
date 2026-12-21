import Q484.Spectral.TargetKirszbraun
import Q484.Spectral.TargetPullback

namespace Q484.Unnumbered
open Q484.Spectral Q484.Tensor

/-- Each scaled finite placement has a single planar realization, valid for
all input tensors and dimensions simultaneously. -/
theorem appBScaleRealizationN7 {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    {T : ImageTarget} (ord : T.ordinary) (ext : T.kirszbraun)
    (a : ℝ) (ha : 0 < a) (y : S → T.Y)
    (short : ∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) :
    ∃ (f : ProbeImage) (p : ℝ × ℝ → T.Y), T.realizes f a p ∧ p ∘ x = y ∧
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℂ),
        f.cost S x D Z = a * T.cost S y D Z := by
  obtain ⟨p,hp,hs⟩ := ext.extension S x a ha y short
  obtain ⟨f,hf⟩ := targetPullback T ord a ha p hs
  refine ⟨f,p,hf,hp,?_⟩
  intro D _ Z
  rw [hf.value,hp]

theorem appBScaleInputN7 {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (M : ℝ) :
    (∀ f, targetImages targets f → f.cost S x D (fun i => (Z i : ℂ)) ≤ M) ↔
    (∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) := by
  constructor
  · intro bound T hT a ha y short
    obtain ⟨f,p,hf,_,cost⟩ :=
      appBScaleRealizationN7 x (ord T hT) (ext T hT) a ha y short
    rw [← cost D (fun i => (Z i : ℂ))]
    exact bound f ⟨T,hT,a,p,hf⟩
  · rintro bound f ⟨T,hT,a,p,hf⟩
    rw [hf.value]
    apply bound T hT a hf.positive (p ∘ x)
    intro i j
    simpa only [hf.metric,Function.comp_apply] using f.short (x i) (x j)

#print axioms appBScaleRealizationN7
#print axioms appBScaleInputN7
end Q484.Unnumbered
