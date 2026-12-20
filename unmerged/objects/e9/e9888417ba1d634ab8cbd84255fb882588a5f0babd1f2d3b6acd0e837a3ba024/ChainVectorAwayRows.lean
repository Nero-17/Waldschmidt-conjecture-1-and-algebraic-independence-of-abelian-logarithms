import Q484.SingleCrystal.ChainVectorAway
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Crystal Real
theorem manyNodeVectorAwayRows {K T : Type} [Field K] [NumberField K] [Fintype T]
    {A : T → AbelianVariety K} (E : ∀ i, VectorExtension (A i))
    (e : ∀ i, (A i).variety.left ⟶ space (Fin 3) K) [∀ i, IsClosedImmersion (e i)]
    (he : ∀ i, e i ≫ projection (Fin 3) K = (A i).variety.hom)
    (s : ∀ i j, standardObject (A i) (e i) j ⟶ (E i).total)
    (hs : ∀ i j, s i j ≫ (E i).projection = standardMap (A i) (e i) j)
    (k : ∀ i, Fin (E i).degree) (R : ∀ i, (E i).points)
    (c : T → K) (A₀ : T → Fin 5 → K) (hmodel : ∀ i, VectorAffineModel (e i) (A₀ i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
    (m N : ℕ) [NeZero N], 0 < m → ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ u, coefficientCost u g (fun _ => 0) ≤ B*(1+log (m*N : ℕ))) ∧
      ∀ (v : FinitePlace F) (r : ZMod N) (x vec : T → F),
      (∀ i, manyNodeVectorRead (E i) (e i) (s i) (k i) (fun _ : Unit => R i)
        (c i) r () (x i) (vec i)) →
      (∀ i, v (x i) ≤ exp (2*log ((v ((m*N:ℕ):F))⁻¹))) →
      ∀ i, v (vec i) ≤ exp (g v) := by
  obtain ⟨B,hB,run⟩ := manyNodeAwayVectorRows E e he s hs k R c A₀ hmodel
  refine ⟨B,hB,?_⟩
  intro F _ _ _ m N _ hm
  obtain ⟨g,hg,cost,bound⟩ := run F m N hm (NeZero.pos N)
  refine ⟨g,hg,cost,?_⟩
  intro v r x vec read hx
  apply bound v vec
  intro i
  obtain ⟨Y,hd,hy,eq,hv⟩ := read i
  exact ⟨Y,r.val,r.val_lt.le,hd,hy,by rw [eq]; exact hx i,hv⟩
#print axioms manyNodeVectorAwayRows
end Q484.JointCrystal
