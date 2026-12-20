import Q484.CrystalFull.TransportMixedRead
import Mathlib.RingTheory.DividedPowerAlgebra.Init
namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra
noncomputable section
variable {U : Type*} [CommRing U]

theorem transportFreeRepr
    (hspan : Submodule.span U (Set.range (fun n : ℕ => dp U n (1:U))) = ⊤)
    (coef : ℕ → DividedPowerAlgebra U U →ₗ[U] U)
    (hd : ∀ n m, coef n (dp U m (1:U)) = if m=n then 1 else 0) :
    ∃ e : DividedPowerAlgebra U U ≃ₗ[U] (ℕ →₀ U),
      ∀ m, e (dp U m (1:U)) = Finsupp.single m 1 := by
  let v := fun n : ℕ => dp U n (1:U)
  let F := Finsupp.linearCombination U v
  have hsur : Function.Surjective F := by
    rw [← LinearMap.range_eq_top]
    unfold F
    rw [Finsupp.range_linearCombination]
    exact hspan
  have val (n : ℕ) : (coef n).comp F = Finsupp.lapply n := by
    ext m
    simp [F,v,hd,Finsupp.single_apply]
  have hinj : Function.Injective F := by
    intro x y h
    ext n
    change Finsupp.lapply (R := U) n x = Finsupp.lapply (R := U) n y
    rw [← val,LinearMap.comp_apply,LinearMap.comp_apply,h]
  let e := LinearEquiv.ofBijective F ⟨hinj,hsur⟩
  refine ⟨e.symm,fun m => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  change dp U m (1:U) = F (Finsupp.single m 1)
  simp [F,v]

#print axioms transportFreeRepr
end
end Q484.CrystalFull
