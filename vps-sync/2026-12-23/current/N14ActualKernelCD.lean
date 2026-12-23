import Q484.Mixed.Grid
import Q484.Mixed.DenseMultiple

namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

theorem n14ActualKernelCD {K T : Type} [Field K] [Fintype T]
    {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left]
    (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (M : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) M.1).toMul))
    (u : Kˣ) (a : T → Kˣ) (v : T → ℤ) (e k : ℕ) (hk : 0 < k)
    (hv : ∀ i, u ^ v i ∈ Subgroup.zpowers u)
    (hind : ∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈
      (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0)
    (units : M.2.toMul = fun i => (a i ^ e / u ^ v i) ^ k)
    (r : ℕ) (hr : 0 < r) {L : Type} [Field L] [Algebra K L]
    (t : productPoints A T L) (f : ProductEnd A T)
    (kill : f.points K (A.extend K (E.project (fieldSource K) (r • M.1)), r • M.2) = 0) :
    f.points L t = 0 := by
  have hd := dense_multiple A milne _ dense r hr
  rw [map_nsmul] at kill
  rw [← f.blocks_eval]
  refine kernel_intersection _ (r • M.2).toMul (extend_support _ hd) ?_
    f.blocks ((f.blocks_eval K _).trans kill) t
  have hcoord : (r • M.2).toMul = fun i => (a i ^ e / u ^ v i) ^ (k*r) := by
    change M.2.toMul ^ r = _
    rw [units]
    funext i
    rw [Pi.pow_apply, pow_mul]
  rw [hcoord]
  exact normalized_characters (⊥ : Subgroup Kˣ) (Subgroup.zpowers u)
    (fun i => a i ^ e) (fun i => u ^ v i) hv hind (k*r) (Nat.mul_pos hk hr)

#print axioms n14ActualKernelCD
end Q484.Mixed
