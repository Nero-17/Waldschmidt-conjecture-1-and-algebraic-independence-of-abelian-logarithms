import Q484.MixedSlots.SupportForms

namespace Q484.MixedSlots
open Q484.Stopping
open scoped Classical
variable {ι : Type*} [DecidableEq ι]

def supported (R : Type*) [CommRing R] (S : Set ι) : Submodule R (ι → R) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro x y hx hy i hi
    simp only [Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a x hx i hi
    simp only [Pi.smul_apply, hx i hi, smul_zero]

theorem supported_eq [Fintype ι] (K : Type*) [Field K] (S : Set ι) :
    supported K S = equationSpace K (supportForms S) := by
  ext x
  exact (mem_supportSpace_iff K S x).symm

noncomputable def supportRestrict (R : Type*) [CommRing R] (S : Set ι) :
    supported R S ≃ₗ[R] (S → R) where
  toFun x i := x.val i.val
  invFun y := ⟨fun i => if h : i ∈ S then y ⟨i,h⟩ else 0, by
    intro i hi
    simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if h : i ∈ S then x.val i else 0) = x.val i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, x.property i hi]
  right_inv y := by
    funext i
    simp [i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]

noncomputable def supportBasis (R : Type*) [CommRing R] (S : Set ι) :
    Module.Basis S R (supported R S) :=
  (Pi.basisFun R S).map (supportRestrict R S).symm

theorem supportBasis_apply (R : Type*) [CommRing R] (S : Set ι) (i : S) :
    (supportBasis R S i).val = Pi.single i.val 1 := by
  funext j
  rw [supportBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (if h : j ∈ S then (Pi.single i (1 : R) : S → R) ⟨j,h⟩ else 0) = _
  by_cases hj : j ∈ S
  · simp [hj, Pi.single_apply, Subtype.ext_iff]
  · have hne : j ≠ i.val := fun h => hj (h.symm ▸ i.property)
    simp [hj, Pi.single_apply, hne, Ne.symm hne]

end Q484.MixedSlots

