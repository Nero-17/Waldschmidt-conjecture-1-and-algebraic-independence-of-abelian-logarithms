import Mathlib

namespace Q484.Height
open scoped TensorProduct

theorem rankFineSplit (p : ℕ) [Fact p.Prime] {G I : Type} [AddCommGroup G]
    [Fintype I] [DecidableEq I]
    (e : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G)) (P : I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = e i) :
    ∃ d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (I → ℤ_[p]) × (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G)),
      (∀ i, d (1 ⊗ₜ[ℤ] P i) = (Pi.single i 1,0)) ∧
      ∀ t : Submodule.torsion ℤ G, d (1 ⊗ₜ[ℤ] t.val) = (0,1 ⊗ₜ[ℤ] t) := by
  let q := (Submodule.torsion ℤ G).mkQ
  let s := e.constr ℤ P
  have hs (i : I) : s (e i) = P i := by simp [s]
  have hqs : q.comp s = LinearMap.id := by
    apply e.ext
    intro i
    rw [LinearMap.comp_apply, hs]
    exact hp i
  have hq (x) : q (s x) = x := DFunLike.congr_fun hqs x
  have ht (t : Submodule.torsion ℤ G) : q t.val = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr t.property
  let m := s.coprod (Submodule.torsion ℤ G).subtype
  have inj : Function.Injective m := by
    rintro ⟨x,t⟩ ⟨y,u⟩ eq
    change s x + t.val = s y + u.val at eq
    have hxy := congrArg q eq
    rw [map_add, map_add, hq, hq, ht, ht, add_zero, add_zero] at hxy
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))
  have sur : Function.Surjective m := by
    intro a
    have ha : a - s (q a) ∈ Submodule.torsion ℤ G := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change q (a - s (q a)) = 0
      rw [map_sub, hq, sub_self]
    exact ⟨(q a, ⟨_,ha⟩), show s (q a) + (a - s (q a)) = a by abel⟩
  let f := (LinearEquiv.ofBijective m ⟨inj,sur⟩).symm
  have ef (i : I) : f (P i) = (e i,0) := by
    apply f.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change P i = s (e i) + 0
    rw [hs,add_zero]
  have et (t : Submodule.torsion ℤ G) : f t.val = (0,t) := by
    apply f.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change t.val = s 0 + t.val
    rw [map_zero,zero_add]
  let b := (e.baseChange ℤ_[p]).equivFun
  refine ⟨((LinearEquiv.baseChange ℤ ℤ_[p] _ _ f).trans
    (TensorProduct.prodRight ℤ ℤ_[p] ℤ_[p] _ _)).trans
      (b.prodCongr (LinearEquiv.refl _ _)), ?_, ?_⟩
  · intro i
    have eb : b (1 ⊗ₜ[ℤ] e i) = Pi.single i 1 := by
      funext j
      simpa [b, Pi.single_apply, eq_comm] using (e.baseChange ℤ_[p]).equivFun_self i j
    simp [ef,eb]
  · intro t
    simp [et]

#print axioms rankFineSplit
end Q484.Height

