import Q484.Curve.StollProductFormula

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry IsDedekindDomain Module
open scoped WithZero
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

theorem rr00GenusOfFinite [Module.Finite k (stollSections C π irr 0)] :
    finrank k (stollSections C π irr 0) = 1 := by
  let S := stollSections C π irr 0
  have one : (1 : F) ∈ S := by
    intro x
    simp
  let A : Subalgebra k F :=
    { S with
      one_mem' := one
      mul_mem' := by
        intro a b ha hb x
        have h := ha x
        have j := hb x
        simp only [Finsupp.zero_apply, WithZero.exp_zero] at h j ⊢
        rw [map_mul]
        exact mul_le_one₀ h zero_le j
      algebraMap_mem' := fun c => by simpa [Algebra.smul_def] using S.smul_mem c one }
  letI : Module.Finite k A := inferInstanceAs (Module.Finite k (stollSections C π irr 0))
  have eq : S = Submodule.span k ({(1 : F)} : Set F) := by
    apply le_antisymm _ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr one))
    intro a ha
    have hi : IsIntegral k a :=
      (Algebra.IsIntegral.isIntegral (R := k) (⟨a,ha⟩ : A)).map A.val
    let b : algebraicClosure k F := ⟨a, hi⟩
    let i : algebraicClosure k F →ₐ[k] k := IsAlgClosed.lift
    let c := i b
    have hb : algebraMap k (algebraicClosure k F) c = b := by
      apply i.injective
      exact (i.commutes c).trans (Algebra.algebraMap_self_apply c)
    have hc : algebraMap k F c = a := congrArg (fun x : algebraicClosure k F => (x : F)) hb
    exact Submodule.mem_span_singleton.mpr ⟨c, by simpa [Algebra.smul_def] using hc⟩
  change finrank k S = 1
  rw [eq, finrank_span_singleton (one_ne_zero : (1 : F) ≠ 0)]
end
end Q484.Curve
