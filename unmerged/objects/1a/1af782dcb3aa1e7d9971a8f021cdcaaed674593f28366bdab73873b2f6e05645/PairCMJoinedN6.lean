import Q484.Crystal.PairCMRefN6
import Q484.Crystal.PairCMExpN6
import Q484.Crystal.PairCMLatticeEndN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.JointCrystal
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
variable {N : Type} [Field N] [NumberField N] {A : AbelianVariety N}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) N} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra N ℂ] {c g₂ : N}


local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
theorem pairCMJoinedN6 (data : MarkedArchClassical E e s c g₂) {L F K : Type} [Field L] [Field K] [Algebra L ℂ] [Algebra L K]
    [Field F] [NumberField F] [Algebra F ℂ] [Algebra L F] [IsScalarTower L F ℂ]
    (w₀ : L) (X : Fin 1 → NeroSL K)
    (δ : ℂ) (Ω : Fin 1 → M₂) (Ω' : Fin 1 × Fin 4 → M₂)
    (A : Fin 1 × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin 1 × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* K) (sc : Fin 1 → K)
    (hd : δ ≠ 0) (hΩ : ∀ i, (Ω i).det = δ)
    (ha : ∀ l, (A l).det = 1) (hb : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (hΩ₀ : (!![data.Λ (1,0),data.Λ (0,1);data.quasi (1,0),data.quasi (0,1)] : M₂).det = δ) (ζ : ℂ) (hζ : ζ^2 + ζ + 1 = 0)
    (hw : algebraMap L ℂ w₀ = 1 + 2*ζ)
    {k T : Type} [Field k] [Field T] [Algebra k T] [DecidableEq T] [Algebra T ℂ]
    {W : Fin 3 → WeierstrassCurve.Affine k} (d : ∀ i, CurveBetti (W i) T)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (i : Fin 3) (hl : data.Λ = (d i).Λ)
    (hz : ∀ z, (d i).exp z ≠ 0 → data.ζ z = tracePeriodZeta (threeShiftPair d hi i) z)
    (ω : ℂ) (hex : ∀ z, (d i).exp z = 0 ↔ ∃ a b : ℤ, z = ω * (a + (b : ℂ)*ζ))
    (hs : ∀ j, sc j ≠ 0) (compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z)
    (available : firstActualWindows w₀ δ Ω'
      !![data.Λ (1,0),data.Λ (0,1);data.quasi (1,0),data.quasi (0,1)] A B σ sc X) :
    actualSingleN6 w₀ X := by
  obtain ⟨f,hf⟩ := pairCMExpN6 (d i) ζ ω hζ hex
  exact pairCMLatticeEndN6 w₀ X δ Ω Ω' _ A B σ sc hd hΩ ha hb period hΩ₀ ζ hζ hw
    d hi i (pairCMRefN6 data d hi i hl hz) f hf hs compat available

#print axioms pairCMJoinedN6
end Q484.Crystal.NeroFirstCopy
