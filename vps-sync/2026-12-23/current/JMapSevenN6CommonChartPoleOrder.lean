import Q484.Local.HyperplaneChart
import Q484.Projection.GGKFractions

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart

namespace Q484.Local

variable {I K Z : Type} [Field K] {X : Scheme.{0}}
  (f : X ⟶ space I K) [IsClosedImmersion f] (c : I)

private theorem chartFractionsN6 [Finite Z] (G : Z → Γ(X, f ⁻¹ᵁ U K c)) (k : I) :
    ∃ (n : ℕ) (b : Z → Γ(X, f ⁻¹ᵁ U K k)), ∀ z,
      X.presheaf.map (homOfLE (inf_le_left :
        (f ⁻¹ᵁ U K k) ⊓ (f ⁻¹ᵁ U K c) ≤ f ⁻¹ᵁ U K k)).op (b z) =
      X.presheaf.map (homOfLE (inf_le_left :
        (f ⁻¹ᵁ U K k) ⊓ (f ⁻¹ᵁ U K c) ≤ f ⁻¹ᵁ U K k)).op (hyperplaneEq f k c ^ n) *
      X.presheaf.map (homOfLE (inf_le_right :
        (f ⁻¹ᵁ U K k) ⊓ (f ⁻¹ᵁ U K c) ≤ f ⁻¹ᵁ U K c)).op (G z) := by
  have h : X.basicOpen (hyperplaneEq f k c) ≤ f ⁻¹ᵁ U K c := by
    rw [hyperplane_basicOpen]
    exact inf_le_right
  have result := Q484.Projection.ggk_fractions (hyperplane_affine f k)
    (hyperplaneEq f k c) h G
  let onOpen : X.Opens → Prop := fun V =>
    ∃ (hk : V ≤ f ⁻¹ᵁ U K k) (hc : V ≤ f ⁻¹ᵁ U K c)
      (n : ℕ) (b : Z → Γ(X, f ⁻¹ᵁ U K k)), ∀ z,
      X.presheaf.map (homOfLE hk).op (b z) =
        X.presheaf.map (homOfLE hk).op (hyperplaneEq f k c ^ n) *
        X.presheaf.map (homOfLE hc).op (G z)
  have overlap : onOpen (X.basicOpen (hyperplaneEq f k c)) :=
    ⟨X.basicOpen_le _, h, result⟩
  rw [hyperplane_basicOpen] at overlap
  obtain ⟨_,_,out⟩ := overlap
  exact out

/-- A single pole order for the entire family on the original affine cover,
including the distinguished chart itself. -/
theorem n6CommonChartPoleOrder [Finite I] [Finite Z] (G : Z → Γ(X, f ⁻¹ᵁ U K c)) :
    ∃ (M : ℕ) (a : ∀ k : I, Z → Γ(X, f ⁻¹ᵁ U K k)), ∀ k z,
      X.presheaf.map (homOfLE (inf_le_left :
        (f ⁻¹ᵁ U K k) ⊓ (f ⁻¹ᵁ U K c) ≤ f ⁻¹ᵁ U K k)).op (a k z) =
      X.presheaf.map (homOfLE (inf_le_left :
        (f ⁻¹ᵁ U K k) ⊓ (f ⁻¹ᵁ U K c) ≤ f ⁻¹ᵁ U K k)).op (hyperplaneEq f k c ^ M) *
      X.presheaf.map (homOfLE (inf_le_right :
        (f ⁻¹ᵁ U K k) ⊓ (f ⁻¹ᵁ U K c) ≤ f ⁻¹ᵁ U K c)).op (G z) := by
  classical
  letI := Fintype.ofFinite I
  choose n b hb using chartFractionsN6 f c G
  let M := Finset.univ.sup n
  refine ⟨M,fun k z => hyperplaneEq f k c ^ (M - n k) * b k z,?_⟩
  intro k z
  have hk : n k ≤ M := Finset.le_sup (f := n) (Finset.mem_univ k)
  rw [map_mul, hb k z, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hk]

#print axioms n6CommonChartPoleOrder
end Q484.Local
