import Q484.HeightFull.MarkedUnitFourChart

namespace Q484.Height.MarkedUnit
variable {F G B I : Type} [Field F] [AddCommGroup G] [AddCommGroup B]
  (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
  (W : B → G) (hW : ∀ x, p (W x) = x)
  (v : AbsoluteValue F ℝ)

theorem window_division_bound (good : B → Prop)
    (centres : I → B) (chart : G → I) (valid : ∀ x, good (p x - centres (chart x)))
    (aux : I → I → I → Fin 4 → B)
    (away : ∀ i j k r, let d := aux i j k r
      good (centres i-d) ∧ good (centres j-d) ∧ good (centres k-(d+d)))
    (pick : ∀ i j k x y, ∃ r, let d := aux i j k r
      good (x-d) ∧ good (y-d) ∧ good (x+y-(d+d)))
    (M H : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (fixed : ∀ i j k r, |modulus v (sectionConstant p κ W hW
      (centres i) (centres j) (centres k) (aux i j k r))| ≤ M)
    (localLaw : ∀ u w, good u → good w → good (u+w) →
      |modulus v (sectionFactor p κ W hW u w)| ≤ H)
    (Y₀ Y : G) (N a : ℕ) (hn : 0 < N) (ha : a ≤ N) (eq : N • Y = a • Y₀) :
    |modulus v (markedCoordinate p κ W hW Y)| ≤
    |modulus v (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW)
      (centres (chart Y₀)) Y₀)| + 2*(M+4*H) +
    |modulus v (sectionFactor p κ W hW (centres (chart Y)) (p Y - centres (chart Y)))| := by
  apply section_division_bound p κ W hW v (centres ∘ chart) Y₀ Y N a hn ha eq
    (D := M+4*H) (by positivity)
  intro x y
  let i := chart x
  let j := chart y
  let k := chart (x+y)
  obtain ⟨r,hx,hy,hs⟩ := pick i j k (p x) (p y)
  obtain ⟨hi,hj,hk⟩ := away i j k r
  let d := aux i j k r
  refine rechart_bound p κ W hW v (centres i) (centres j) (centres k) d
    (p x) (p y) M H (fixed i j k r) ?_ ?_ ?_ ?_
  · apply localLaw _ _ hi (valid x)
    rwa [show centres i-d+(p x-centres i) = p x-d by abel]
  · apply localLaw _ _ hj (valid y)
    rwa [show centres j-d+(p y-centres j) = p y-d by abel]
  · apply localLaw _ _ hx hy
    rwa [show p x-d+(p y-d) = p x+p y-(d+d) by abel]
  · apply localLaw _ _ hk
    · rw [← map_add]
      exact valid (x+y)
    · rwa [show centres k-(d+d)+(p x+p y-centres k) = p x+p y-(d+d) by abel]

#print axioms window_division_bound
end Q484.Height.MarkedUnit
