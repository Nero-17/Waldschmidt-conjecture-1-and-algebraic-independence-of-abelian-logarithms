import Q484.Main.N7CommonGaussRadius
import Q484.AddChange.Torsion
import Q484.AddBounds.Restriction
import Q484.AddSection.FiniteTorsion

open Q484.AddBounds
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

include he hV in
theorem n7_torsion_common_radius [NumberField K] [Fintype I] [Finite D]
    (f : D → Γ(E.total.left,V)) (p : ℕ) [Fact p.Prime]
    (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    {J : Type} (degree : J → ℕ) (coeff : E.ambientPoints L → J → ℝ)
    (growth : ∀ B : ℝ, 0 < B → ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (T : E.ambientPoints L) (hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V),
        (∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B) →
        ∀ k, coeff T k ≤ C * R ^ degree k) :
    ∃ r C : ℝ, 0 < r ∧ r < δ ∧ ∀ (T : E.ambientPoints L)
      (a : MaxChart e (E.project _ T)) (n : ℕ), ¬ p ∣ n → n • T = 0 →
      c ≤ ‖a.coord i‖ → ∀ k, coeff T k * r ^ degree k ≤ C * (1 / 2 : ℝ) ^ degree k := by
  obtain ⟨B,hB,hbound⟩ := torsion_bounds E e he i V hV f p L c hc
  obtain ⟨C,R,hC,hR,hcoeff⟩ := growth B hB
  obtain ⟨r,hr,hrδ,hgauss⟩ := Q484.Main.n7_common_gauss_radius degree
    (fun (_ : Unit) k => C * R ^ degree k) C R δ hC hR hδ (fun _ _ => le_rfl)
  refine ⟨r,C,hr,hrδ,?_⟩
  intro T a n hpn ht hlow k
  obtain ⟨hb,hf⟩ := hbound T a n hpn ht hlow
  exact (mul_le_mul_of_nonneg_right (hcoeff T hb hf k) (pow_nonneg hr.le _)).trans
    (hgauss () k).1

#print axioms n7_torsion_common_radius
end Q484.AddChange
