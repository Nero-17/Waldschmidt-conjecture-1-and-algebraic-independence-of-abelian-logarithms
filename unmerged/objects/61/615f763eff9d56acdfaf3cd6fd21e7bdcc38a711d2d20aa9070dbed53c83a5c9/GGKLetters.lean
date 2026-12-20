import Q484.Main.ChartLetters
import Q484.Projection.GGKComparison

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.Readout
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

theorem chart_letters_of_ggk {K L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] {p : ℕ}
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {e : (Fin n → L) → E.ambientPoints L} {l : E.points →+ (Fin n → L)}
    (c : E.parameters (Fin n)) (good : chartGood c)
    (h : receivingChart Ω p E e l) (hg : GGKComparison (K := K) A) :
    ∃ B : ℝ, 0 < B ∧ ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) ∧
        ∃ (J : Type) (_ : Fintype J) (r : ℤ) (C : RegularChart E.total (r • P).toMul J),
          IsAffineOpen C.U ∧
          (letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ q : MvPolynomial J K, aeval C.coord q = s) ∧
          uniformReceiving (Ω := Ω) E e (l P) C.U C.coord B p P ∧
          characterControl C c good P := by
  exact chart_letters c good h (silvermanHeight_of_ggk hg)

end Q484.Main
