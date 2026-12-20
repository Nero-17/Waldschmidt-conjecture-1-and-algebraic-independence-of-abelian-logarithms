import Q484.SingleCrystal.ChainVectorReceive
import Q484.JointCrystal.ManyNodeAwayVectorRows
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (k : Fin E.degree) (R : I → E.points)

open Real Finset
include he hs in
theorem manyNodeVectorAway (A₀ : Fin 5 → K) (hcurve : VectorAffineModel e A₀) (c : K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
    (m N : ℕ) [NeZero N], 0 < m → ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ u, coefficientCost u g (fun _ => 0) ≤ B*(1+log (m*N : ℕ))) ∧
      ∀ (v : FinitePlace F) (r : ZMod N) (t : I) (x b : F),
      manyNodeVectorRead E e s k R c r t x b →
      v x ≤ exp (2*log ((v ((m*N:ℕ):F))⁻¹)) → v b ≤ exp (g v) := by
  choose B hB run using fun i => manyNodeAwayVector E e he s hs k (R i) c A₀ hcurve
  refine ⟨∑ i, B i, sum_nonneg (fun i _ => hB i),?_⟩
  intro F _ _ _ m N _ hm
  choose g hg cost bound using fun i => run i F m N hm (NeZero.pos N)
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
  · intro v r i x b read hx
    obtain ⟨Y,hd,hy,eq,hv⟩ := read
    rw [hv]
    rw [← eq] at hx
    exact (bound i v Y r.val r.val_lt.le hd hy hx).trans (exp_le_exp.mpr
      (single_le_sum (f:=fun j => g j v) (fun j _ => hg j v) (mem_univ i)))
#print axioms manyNodeVectorAway
end Q484.JointCrystal
