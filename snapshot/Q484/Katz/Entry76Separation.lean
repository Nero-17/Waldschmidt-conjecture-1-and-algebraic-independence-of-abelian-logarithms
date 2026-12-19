import Q484.Katz.Geometric
import Q484.Crystal.Katz
import Q484.Crystal.GraphCharts

namespace Q484.Katz
open Q484.Crystal MvPolynomial

variable {K : Type} [NormedField K] [CharZero K] [DecidableEq K]

/-- A homomorphism given on a cofinite affine open by two rational functions.
The source and target may be different Weierstrass models. -/
def isogenyChart (W U : WeierstrassCurve K)
    (f : W.toAffine.Point →+ U.toAffine.Point) (D : Set W.toAffine.Point) : Prop :=
  Dᶜ.Finite ∧ ∃ P Q : Bool → MvPolynomial Bool K, ∀ x ∈ D,
    x ∈ affineOpen W.toAffine ∧
    (∀ i, eval (affineCoords W.toAffine x) (Q i) ≠ 0) ∧
    f x ∈ affineOpen U.toAffine ∧
    ∀ i, affineCoords U.toAffine (f x) i =
      eval (affineCoords W.toAffine x) (P i) / eval (affineCoords W.toAffine x) (Q i)

/-- Over an algebraically closed field, the geometric relation on j-invariants.
No degree or cyclicity constraint is imposed. -/
def geometricIsogeny (j k : K) : Prop :=
  ∃ (W U : WeierstrassCurve K) (_ : W.IsElliptic) (_ : U.IsElliptic),
    W.j = j ∧ U.j = k ∧
    ∃ (f : W.toAffine.Point →+ U.toAffine.Point) (D : Set W.toAffine.Point),
      f ≠ 0 ∧ isogenyChart W U f D

theorem isogenyChart.cover [IsAlgClosed K] {W U : WeierstrassCurve K} [W.IsElliptic]
    {f : W.toAffine.Point →+ U.toAffine.Point} {D : Set W.toAffine.Point}
    (h : isogenyChart W U f D) :
    {x | f x = 0}.Finite ∧
    ∃ t ∈ D, (∀ x, x ∈ D ∨ x + t ∈ D) ∧
      ∀ x, x + t ∈ D → f x = f (x + t) - f t := by
  obtain ⟨hd,P,Q,chart⟩ := h
  letI : Infinite W.toAffine.Point := infinite_affine_points W.toAffine
  obtain ⟨t,ht,cover,formula,_⟩ := two_chart_extension D hd f f (fun _ _ => rfl)
  refine ⟨hd.subset ?_,t,ht,cover,formula⟩
  intro x hx hD
  exact (chart x hD).2.2.1 hx

namespace ModelData
variable {F : Type} [Field F] (G : ModelData F K)

/-- Sebbar–Besrour, Theorem 8.10 (pp. 31–32) and the final sentence
of the proof of Corollary 8.6 (p. 28). The latter excludes the exceptional
pair in either direction for arbitrary degree by the distinct CM fields. -/
theorem entry76_separation
    (classification : ∀ {j : K}, G.family.zeroAt j → j = 0 ∨ j = 1728 ∨ Transcendental ℚ j)
    (isog : K → K → Prop)
    (sb810 : ∀ j k, G.family.zeroAt j → G.family.zeroAt k → j ≠ k →
      isog j k → IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (sb86 : ¬ isog 0 1728 ∧ ¬ isog 1728 0)
    {j k : K} (hj : G.family.zeroAt j) (hk : G.family.zeroAt k) (hne : j ≠ k) :
    ¬ isog j k := by
  refine katz_zero_separation hne _ (sb810 j k hj hk hne) ?_ ?_ ?_
  · exact fun h₀ h₁ => ((classification hj).resolve_left h₀).resolve_left h₁
  · exact fun h₀ h₁ => ((classification hk).resolve_left h₀).resolve_left h₁
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact sb86.1
    · exact sb86.2

theorem entry76_geometric_separation
    (classification : ∀ {j : K}, G.family.zeroAt j → j = 0 ∨ j = 1728 ∨ Transcendental ℚ j)
    (sb810 : ∀ j k, G.family.zeroAt j → G.family.zeroAt k → j ≠ k →
      geometricIsogeny j k → IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (sb86 : ¬ geometricIsogeny (0 : K) 1728 ∧ ¬ geometricIsogeny (1728 : K) 0)
    {j k : K} (hj : G.family.zeroAt j) (hk : G.family.zeroAt k) (hne : j ≠ k) :
    ¬ geometricIsogeny j k :=
  G.entry76_separation classification geometricIsogeny sb810 sb86 hj hk hne

#print axioms isogenyChart.cover
#print axioms entry76_geometric_separation
end ModelData
end Q484.Katz
