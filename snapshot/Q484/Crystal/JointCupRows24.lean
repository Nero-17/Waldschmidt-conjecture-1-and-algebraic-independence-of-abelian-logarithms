import Q484.Crystal.ExceptionNeroSpecialN7Comparison
import Q484.Crystal.ExceptionNeroCupCMRead23

open CategoryTheory IsLocalRing Module
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
set_option maxHeartbeats 5000000

theorem jointCupRows24
    {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H L ι : Type} [Field K] [AddCommGroup H] [Module K H]
    [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3] (lift : L →+* K)
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dr : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dr)
    (cc : ∀ X : C, crys.obj (Opposite.op X) →ₗ[K] crys.obj (Opposite.op X) →ₗ[K] K)
    (dc : ∀ S : M, dr.obj (Opposite.op S) →ₗ[K] dr.obj (Opposite.op S) →ₗ[K] K)
    (isoCup : ∀ {X Y : C} (m : X ≅ Y) z w,
      cc X ((crys.map m.hom.op).hom z) ((crys.map m.hom.op).hom w) = cc Y z w)
    (compareCup : ∀ S : M, ∀ z w,
      dc S ((compare.hom.app (Opposite.op S)).hom z)
        ((compare.hom.app (Opposite.op S)).hom w) = cc (red.obj S) z w)
    {Y : C} (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (g : (K × K) ≃ₗ[K] H)
    (origin : cc Y (yc.symm (g (1,0))) (yc.symm (g (0,1))) = 1)
    (S : ι → M) (m : ∀ i, red.obj (S i) ≅ Y)
    (Z : ι → Type) [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    (a : ∀ i, dr.obj (Opposite.op (S i)) ≃ₗ[K] Z i)
    (x : ∀ i, H ≃ₗ[K] Z i)
    (source : ∀ i, x i = specialN7Comparison red crys dr compare (m i) yc (a i))
    (d : ∀ i, Basis (Fin 2) K (Z i))
    (cup : ∀ i, Z i →ₗ[K] Z i →ₗ[K] K)
    (coords : ∀ i z w, cup i (a i z) (a i w) = dc (S i) z w)
    (basisCup : ∀ i, dc (S i) ((a i).symm (d i 0)) ((a i).symm (d i 1)) = 1) :
    (∀ i, cup i (d i 0) (d i 1) = 1) ∧
    ∃ μ : ι → BV, (∀ i, cup i (x i (g (1,0))) (x i (g (0,1))) = lift (μ i : L)) ∧
      ∀ i n, (-3 : firstCMLevelRing BV n) * algebraMap BV (firstCMLevelRing BV n) (μ i) = -3 := by
  refine ⟨?_, fun _ => 1, ?_, ?_⟩
  · intro i
    simpa only [LinearEquiv.apply_symm_apply] using
      (coords i ((a i).symm (d i 0)) ((a i).symm (d i 1))).trans (basisCup i)
  · intro i
    have read (z : H) : x i z = a i ((compare.hom.app (Opposite.op (S i))).hom
        ((crys.map (m i).hom.op).hom (yc.symm z))) := by
      rw [source i]
      simpa only [LinearEquiv.apply_symm_apply] using
        specialN7ComparisonApply red crys dr compare (m i) yc (a i) (yc.symm z)
    rw [read, read, coords, compareCup, isoCup, origin]
    exact (map_one lift).symm
  · intro i n
    rw [map_one, mul_one]

#print axioms jointCupRows24
end Q484.Crystal.NeroFirstCopy
