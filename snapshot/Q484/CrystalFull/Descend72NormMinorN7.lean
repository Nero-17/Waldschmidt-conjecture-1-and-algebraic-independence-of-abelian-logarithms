import Mathlib

namespace Q484.CrystalFull
open Matrix

def descend72NormFunctionsN7 {K P : Type*} [Field K] (X Y : P → K) :
    Fin 6 → P → K :=
  ![1, X, Y, X ^ 2, X * Y, X ^ 3]

theorem descend72NormMinorN7 {K P : Type*} [Field K] (X Y : P → K)
    (ind : LinearIndependent K (descend72NormFunctionsN7 X Y)) :
    ∃ p : Fin 6 → P, Function.Injective p ∧
      (Matrix.of fun r j => descend72NormFunctionsN7 X Y j (p r)).det ≠ 0 := by
  classical
  let F := descend72NormFunctionsN7 X Y
  let ev : P → (Fin 6 → K) →ₗ[K] K := fun p =>
    ∑ j : Fin 6, F j p • (LinearMap.proj j : (Fin 6 → K) →ₗ[K] K)
  have eval (p : P) (v : Fin 6 → K) : ev p v = ∑ j, F j p * v j := by
    simp [ev, LinearMap.sum_apply]
  obtain ⟨J, a, ha, hs, hi⟩ := exists_linearIndependent' K ev
  letI : Finite J := hi.finite
  letI := Fintype.ofFinite J
  let read : (Fin 6 → K) →ₗ[K] (J → K) := LinearMap.pi (ev ∘ a)
  have inject : Function.Injective read := by
    apply (injective_iff_map_eq_zero read).mpr
    intro v hv
    let test : ((Fin 6 → K) →ₗ[K] K) →ₗ[K] K :=
      { toFun := fun φ => φ v
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have ker : Submodule.span K (Set.range ev) ≤ LinearMap.ker test := by
      rw [← hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun hv j)
    have hz : ∑ j, v j • F j = 0 := by
      funext p
      have e : ev p v = 0 :=
        LinearMap.mem_ker.mp (ker (Submodule.subset_span ⟨p, rfl⟩))
      rw [eval] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_comm] using e
    exact funext (Fintype.linearIndependent_iff.mp ind v hz)
  have hc : Fintype.card J = 6 := by
    have upper := hi.fintype_card_le_finrank
    have lower := LinearMap.finrank_le_finrank_of_injective inject
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at upper
    simp only [Module.finrank_pi, Fintype.card_fin] at upper lower
    exact le_antisymm upper lower
  let e := Fintype.equivFinOfCardEq hc
  let M : Matrix (Fin 6) (Fin 6) K := Matrix.of fun r j => F j (a (e.symm r))
  refine ⟨a ∘ e.symm, ha.comp e.symm.injective, ?_⟩
  change M.det ≠ 0
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply inject
  funext j
  change ev (a j) v = ev (a j) w
  rw [eval, eval]
  simpa only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
    using congrFun h (e j)

#print axioms descend72NormMinorN7
end Q484.CrystalFull
