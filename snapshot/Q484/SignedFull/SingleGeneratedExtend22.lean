import Q484.HeightFull.RankArchGeneratedGamma
namespace Q484.HeightFull
open Q484.Geometry
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1500000

theorem singleGeneratedExtend22 {K : Type} [Field K] (C : AbelianVariety K)
    (F : Type) [Field F] [Algebra K F]
    {I B : Type} [Fintype I] [AddCommGroup B]
    (φ₀ : C.points →+ B) (sur : Function.Surjective φ₀)
    (Q : I → B) (ind : LinearIndependent ℤ Q) :
    LinearIndependent ℤ (fun i => C.extend F (Function.surjInv sur (Q i))) := by
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro a h
  have hbase : ∑ i, a i • Function.surjInv sur (Q i) = 0 := by
    apply C.extend_injective F
    rw [map_zero, map_sum]
    simp only [map_zsmul]
    exact h
  apply ind a
  simpa only [map_sum, map_zsmul, Function.surjInv_eq, map_zero] using congrArg φ₀ hbase

#print axioms singleGeneratedExtend22
end Q484.HeightFull