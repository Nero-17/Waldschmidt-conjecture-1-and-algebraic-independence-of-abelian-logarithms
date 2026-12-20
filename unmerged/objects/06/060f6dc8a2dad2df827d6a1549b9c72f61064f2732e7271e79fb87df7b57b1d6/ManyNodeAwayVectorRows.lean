import Q484.JointCrystal.ManyNodeAwayVector
import Q484.HeightFull.MarkedFiniteCombine
namespace Q484.JointCrystal
open Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

open Real Q484.Height Finset
theorem manyNodeAwayVectorRows {L I : Type} [Field L] [NumberField L] [Fintype I]
    {A : I → AbelianVariety L} (E : ∀ i, VectorExtension (A i))
    (e : ∀ i, (A i).variety.left ⟶ space (Fin 3) L) [∀ i, IsClosedImmersion (e i)]
    (he : ∀ i, e i ≫ projection (Fin 3) L = (A i).variety.hom)
    (s : ∀ i j, standardObject (A i) (e i) j ⟶ (E i).total)
    (hs : ∀ i j, s i j ≫ (E i).projection = standardMap (A i) (e i) j)
    (k : ∀ i, Fin (E i).degree) (R : ∀ i, (E i).points)
    (c : I → L) (A₀ : I → Fin 5 → L) (hmodel : ∀ i, VectorAffineModel (e i) (A₀ i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (m N : ℕ), 0 < m → 0 < N → ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ u, coefficientCost u g (fun _ => 0) ≤ B*(1+log (m*N : ℕ))) ∧
      ∀ (v : FinitePlace F) (vec : I → F),
      (∀ i, ∃ (Y : (E i).ambientPoints F) (j : ℕ), j ≤ N ∧
        N • Y = j • restrictPoints (E i).total (fieldPointArrow L F) (R i) ∧
        ∃ hy : ((E i).project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e i ⁻¹ᵁ U L 2,
        v (pivotRatios (e i) 2 ((E i).project _ Y) hy 0) ≤ exp (2*log ((v ((m*N:ℕ):F))⁻¹)) ∧
        vec i = vectorAt (E i) Y (sectionValueAt (E i) (e i) (s i) 2 ((E i).project _ Y) hy)
          (k i) / algebraMap L F (c i)) → ∀ i, v (vec i) ≤ exp (g v) := by
  choose B hB run using fun i => manyNodeAwayVector (E i) (e i) (he i) (s i) (hs i)
    (k i) (R i) (c i) (A₀ i) (hmodel i)
  refine ⟨∑ i, B i, sum_nonneg (fun i _ => hB i),?_⟩
  intro F _ _ _ m N hm hn
  choose g hg cost bound using fun i => run i F m N hm hn
  refine ⟨fun v => ∑ i, g i v, fun v => sum_nonneg (fun i _ => hg i v),?_,?_⟩
  · intro u
    have eq (t : Finset I) : coefficientCost u (fun v => ∑ i ∈ t, g i v) (fun _ => 0) =
        ∑ i ∈ t, coefficientCost u (g i) (fun _ => 0) := by
      induction t using Finset.induction_on with
      | empty => simp [coefficientCost]
      | @insert a t ha ih =>
        simp only [sum_insert ha, markedFiniteAdd, ih]
    rw [eq, sum_mul]
    exact sum_le_sum (fun i _ => cost i u)
  · intro v vec h i
    obtain ⟨Y,j,hj,hd,hy,hx,hv⟩ := h i
    rw [hv]
    exact (bound i v Y j hj hd hy hx).trans (exp_le_exp.mpr
      (single_le_sum (f:=fun j => g j v) (fun j _ => hg j v) (mem_univ i)))
#print axioms manyNodeAwayVectorRows
end Q484.JointCrystal
