import Q484.Rank.ReducedProductCore

namespace Q484.HeightFull
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

private theorem reducedAtClosedPoints (K L R : Type) [Field K] [CharZero K]
    [Field L] [CommRing R] [Algebra K L] [Algebra K R]
    [Algebra.FiniteType K R] [_root_.IsReduced R] :
    _root_.IsReduced (TensorProduct K L R) := by
  classical
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  constructor
  intro x hx
  let b := Module.Free.chooseBasis K L
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := R) b
  apply e.injective
  rw [map_zero]
  ext i
  change e x i = 0
  apply _root_.IsReduced.eq_zero
  change e x i ∈ (⊥ : Ideal R).radical
  rw [Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro m ⟨_, hm⟩
  letI : m.IsMaximal := hm
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  letI : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  letI : Algebra.FormallyUnramified K (R ⧸ m) :=
    Algebra.FormallyUnramified.of_isSeparable K (R ⧸ m)
  letI : _root_.IsReduced (L ⊗[K] (R ⧸ m)) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let ev := Algebra.TensorProduct.map (AlgHom.id K L) (Ideal.Quotient.mkₐ K m)
  let d := TensorProduct.equivFinsuppOfBasisLeft (N := R ⧸ m) b
  have he (z : L ⊗[K] R) : Ideal.Quotient.mkₐ K m (e z i) = d (ev z) i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
    | tmul u v =>
      simp only [e, d, ev, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ K m (e x i) = 0
  rw [he, (hx.map ev).eq_zero, map_zero]
  rfl

theorem descendReduced {L : Type} [Field L] [NumberField L]
    (X : Over (Spec (.of L))) [AlgebraicGeometry.IsReduced X.left]
    [LocallyOfFiniteType X.hom] : AlgebraicGeometry.IsReduced (X ⊗ X).left :=
  Q484.Rank.reduced_product_of_extension
    (fun E R _ _ _ _ _ _ => reducedAtClosedPoints L E R) X

#print axioms descendReduced
end Q484.HeightFull

