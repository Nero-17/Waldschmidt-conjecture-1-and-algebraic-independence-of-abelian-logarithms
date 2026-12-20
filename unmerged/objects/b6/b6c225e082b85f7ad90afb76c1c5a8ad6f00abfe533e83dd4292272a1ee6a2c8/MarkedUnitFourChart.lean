import Q484.HeightFull.MarkedUnitDivision
import Q484.HeightFull.MarkedUnitSupport
import Q484.HeightFull.MarkedUnitRechartScale

namespace Q484.Height.MarkedUnit
variable {F G B J : Type} [Field F] [AddCommGroup G] [AddCommGroup B] [Finite J]
  (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
  (W : B → G) (hW : ∀ x, p (W x) = x)
  (v : AbsoluteValue F ℝ)

theorem rechart_bound (a b c d x y : B) (M H : ℝ)
    (hc : |modulus v (sectionConstant p κ W hW a b c d)| ≤ M)
    (ha : |modulus v (sectionFactor p κ W hW (a-d) (x-a))| ≤ H)
    (hb : |modulus v (sectionFactor p κ W hW (b-d) (y-b))| ≤ H)
    (hx : |modulus v (sectionFactor p κ W hW (x-d) (y-d))| ≤ H)
    (hy : |modulus v (sectionFactor p κ W hW (c-(d+d)) (x+y-c))| ≤ H) :
    |modulus v (sectionError p κ (translatedSection W)
      (translatedSection_proj p W hW) a b c x y)| ≤ M + 4 * H := by
  rw [translatedRechartScale p κ W hW a b c d x y,section_modulus_div,modulus_mul,modulus_mul,modulus_mul]
  have bound (r s t u w : ℝ) (hr : |r| ≤ M) (hs : |s| ≤ H) (ht : |t| ≤ H)
      (hu : |u| ≤ H) (hw : |w| ≤ H) : |r+s+t+u-w| ≤ M+4*H := by
    rw [show M+4*H = M+H+H+H+H by ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hr hs)) ht)) hu)) hw)
  exact bound _ _ _ _ _ hc ha hb hx hy
theorem four_chart_bound (P : J → B) (A : B) (hA : addOrderOf A = 0)
    (a b c : B) :
    ∃ n : Fin 4 → ℕ, ∀ (x y : B) (M H : ℝ), x-a ∉ markedSupport P →
      y-b ∉ markedSupport P → x+y-c ∉ markedSupport P →
      (∀ k, |modulus v (sectionConstant p κ W hW a b c (n k • A))| ≤ M) →
      (∀ k, let d := n k • A
        ∀ u w, (u = a-d ∧ w = x-a ∨ u = b-d ∧ w = y-b ∨
          u = x-d ∧ w = y-d ∨ u = c-(d+d) ∧ w = x+y-c) → avoidsPair P u w →
          |modulus v (sectionFactor p κ W hW u w)| ≤ H) →
      |modulus v (sectionError p κ (translatedSection W)
        (translatedSection_proj p W hW) a b c x y)| ≤ M + 4 * H := by
  obtain ⟨n,hn⟩ := marked_unit_four_pairs P A hA a b c
  refine ⟨n,?_⟩
  intro x y M H ha hb hc hM hH
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := hn x y ha hb hc
  exact rechart_bound p κ W hW v a b c (n k • A) x y M H (hM k)
    (hH k _ _ (.inl ⟨rfl,rfl⟩) h₁)
    (hH k _ _ (.inr (.inl ⟨rfl,rfl⟩)) h₂)
    (hH k _ _ (.inr (.inr (.inl ⟨rfl,rfl⟩))) h₃)
    (hH k _ _ (.inr (.inr (.inr ⟨rfl,rfl⟩))) h₄)

#print axioms four_chart_bound
end Q484.Height.MarkedUnit


