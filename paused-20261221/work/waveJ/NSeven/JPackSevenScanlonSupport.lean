import JPackSevenComponentModel
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false

theorem n7_scanlon_support {K L I : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) (i : I)
    {n : ℕ} (D : Fin n → Set (A.pointsOver L))
    (hD : {P : A.pointsOver L | ¬ inChart (show Spec (.of L) ⟶ space I K from P.toMul.left ≫ f) i} = ⋃ l, D l)
    (w : Fin n → A.pointsOver L → ℝ)
    (scanlon : ∀ l, ∃ B : ℝ, ∀ P : A.pointsOver L,
      (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∉ D l → w l P ≤ B) :
    ∃ B : Fin n → ℝ, ∀ P : A.pointsOver L,
      (∃ k : ℕ, 0 < k ∧ k • P = 0) → inChart (show Spec (.of L) ⟶ space I K from P.toMul.left ≫ f) i →
      ∀ l, P ∉ D l ∧ w l P ≤ B l := by
  choose B hB using scanlon
  refine ⟨B,?_⟩
  intro P tors hi l
  have hn : P ∉ D l := by
    intro hp
    have hu : P ∈ ⋃ t, D t := Set.mem_iUnion.mpr ⟨l,hp⟩
    rw [← hD] at hu
    exact hu hi
  exact ⟨hn,hB l P tors hn⟩

end Q484.PackSeven


