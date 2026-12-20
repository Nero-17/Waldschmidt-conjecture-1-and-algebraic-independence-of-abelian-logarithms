import Q484.HeightFull.OrbitDivisionAt

namespace Q484.Height
open Q484.Upper
noncomputable section
variable {κ L F T P : Type} [Fintype κ] [DecidableEq κ] [Field L] [Field F] [Algebra L F]
    {d N : ℕ}

def orbitGridPerm (e : Fin d ≃ κ) (A : CoordinateAut κ N) :
    Equiv.Perm (Multiplicative (Fin d → ZMod N)) where
  toFun x := Multiplicative.ofAdd (A (x.toAdd ∘ e.symm) ∘ e)
  invFun x := Multiplicative.ofAdd (A.symm (x.toAdd ∘ e.symm) ∘ e)
  left_inv x := by
    change Multiplicative.ofAdd (A.symm ((A (x.toAdd ∘ e.symm) ∘ e) ∘ e.symm) ∘ e) = x
    rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id, A.symm_apply_apply,
      Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    rfl
  right_inv x := by
    change Multiplicative.ofAdd (A ((A.symm (x.toAdd ∘ e.symm) ∘ e) ∘ e.symm) ∘ e) = x
    rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id, A.apply_symm_apply,
      Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    rfl
def orbitBaseJet (den : T → P) (point : T → P → F) (pol : MvPolynomial (T × P) L) : F :=
  MvPolynomial.eval₂Hom (algebraMap L F) (fun j : T × P => point j.1 j.2 / point j.1 (den j.1)) pol

theorem orbitBaseJet_map (den : T → P) (γ : F ≃ₐ[L] F)
    (x y : T → P → F) (h : ∀ t, ∃ u : Fˣ, ∀ j, γ (x t j) = (u : F) * y t j)
    (pol : MvPolynomial (T × P) L) :
    γ (orbitBaseJet den x pol) = orbitBaseJet den y pol := by
  let φ := fun z : T → P → F => MvPolynomial.eval₂Hom (algebraMap L F)
    (fun j : T × P => z j.1 j.2 / z j.1 (den j.1))
  have he : γ.toRingEquiv.toRingHom.comp (φ x) = φ y := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change γ (φ x (MvPolynomial.C a)) = φ y (MvPolynomial.C a)
      simp [φ]
    · rintro ⟨t,j⟩
      obtain ⟨u,hu⟩ := h t
      change γ (φ x (MvPolynomial.X (t,j))) = φ y (MvPolynomial.X (t,j))
      simp [φ,hu] <;>
        exact mul_div_mul_left _ _ u.ne_zero
  exact DFunLike.congr_fun he pol

end
#print axioms orbitBaseJet_map
end Q484.Height

