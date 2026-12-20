import Q484.HeightFull.RankPencilBasis
import Q484.HeightFull.BernardiGrid
open scoped TensorProduct
namespace Q484.Height
theorem rank65PencilOfJoint {I G T F : Type} [LinearOrder I] [Fintype I] [Nonempty I]
    [AddCommGroup G] {p : ℕ} [Fact p.Prime] [Field T] [Field F]
    [Algebra F T] [Algebra ℚ_[p] T]
    (P : I → G) (q : G →+ ℚ_[p]) (h : G → ℚ_[p])
    (B : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] G))
    (linear : (ℚ_[p] ⊗[ℤ] G) →ₗ[ℚ_[p]] ℚ_[p])
    (hB : ∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y)
    (hlin : ∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x)
    (hs : ∀ x y, heightPolar h x y = heightPolar h y x)
    (joint : AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p] T (q (P i)))
        (fun z : PairIndex I => algebraMap ℚ_[p] T
          (heightPolar h (P z.val.1) (P z.val.2))))) :
        ∀ basis : Module.Basis I ℚ_[p] (ℚ_[p] ⊗[ℤ] G),
          (∀ i, basis i = (1 : ℚ_[p]) ⊗ₜ[ℤ] P i) →
          let M := LinearMap.BilinForm.toMatrix basis B
          let v := fun i => linear (basis i)
          let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
          (∀ s : Bool → ℚ_[p], (∀ c : ℚ_[p], s false - c * s true =
            (M + c • Matrix.vecMulVec v v).det) ↔ s = r) ∧
          AlgebraicIndependent F (fun i => algebraMap ℚ_[p] T (r i)) ∧
          Transcendental F (algebraMap ℚ_[p] T (r false / r true)) ∧
          ∀ c : ℚ_[p], ¬ (B + c • linear.smulRight linear).Nondegenerate ↔
            c = r false / r true := by
  intro basis hb
  have symm (i j : I) : B (basis i) (basis j) = B (basis j) (basis i) := by
    rw [hb,hb,hB,hB]
    exact hs _ _
  refine sw_pencil_of_joint basis B linear _ (rankPairEntries_mk basis B symm)
    (rankPairOrder basis B linear ?_)
  simpa only [hb,hlin,hB] using joint

#print axioms rank65PencilOfJoint
end Q484.Height
