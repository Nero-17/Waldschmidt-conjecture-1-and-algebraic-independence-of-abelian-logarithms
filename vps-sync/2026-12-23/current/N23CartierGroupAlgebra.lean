import Mathlib

namespace Q484.CrystalFull

noncomputable section
variable {k B H : Type*} [Field k] [CommRing B] [Algebra k B] [CommGroup H]
    (I : Ideal B) (e : (B ⧸ I) ≃ₐ[k] MonoidAlgebra k H)

def n23CartierPoint : B →ₐ[k] k :=
  (MonoidAlgebra.lift k k H 1).comp (e.toAlgHom.comp (Ideal.Quotient.mkₐ k I))

set_option backward.isDefEq.respectTransparency false in
theorem n23CartierGroupAlgebra [FiniteDimensional k B] [Finite H]
    (a : ℕ) (hH : Nat.card H = 2 ^ a) :
    Module.finrank k (B ⧸ (I.restrictScalars k)) = 2 ^ a ∧
    ∀ P : B →ₐ[k] k, I ≤ RingHom.ker P.toRingHom →
      ∃ χ : H →* kˣ,
        (∀ h : H, ∀ b : B, e (Ideal.Quotient.mk I b) = MonoidAlgebra.of k H h →
          P b = (χ h : k)) ∧
        (χ = 1 ↔ P = n23CartierPoint I e) := by
  constructor
  · exact e.toLinearEquiv.finrank_eq.trans
      ((Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis H k)).trans hH)
  intro P hP
  let q := Ideal.Quotient.mkₐ k I
  let F := Ideal.Quotient.liftₐ I P (fun b hb => hP hb)
  let G := F.comp e.symm.toAlgHom
  let A := MonoidAlgebra.lift k k H (1 : H →* k)
  let χ := ((MonoidAlgebra.lift k k H).symm G).toHomUnits
  have ev (h : H) : (χ h : k) = G (MonoidAlgebra.of k H h) := rfl
  have pull (b : B) : G (e (q b)) = P b := by
    change F (e.symm (e (q b))) = P b
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I P (fun b hb => hP hb)) b
  refine ⟨χ, ?_, ?_⟩
  · intro h b hb
    change e (q b) = _ at hb
    rw [ev, ← hb, pull]
  have aug (h : H) : A (MonoidAlgebra.of k H h) = 1 :=
    MonoidAlgebra.lift_of (1 : H →* k) h
  constructor
  · intro hc
    have eq : G = A := by
      apply (MonoidAlgebra.lift k k H).symm.injective
      apply MonoidHom.ext
      intro h
      change G (MonoidAlgebra.of k H h) = A (MonoidAlgebra.of k H h)
      rw [← ev, hc, aug] <;> rfl
    apply AlgHom.ext
    intro b
    change P b = A (e (q b))
    rw [← pull b, eq]
  · intro hp
    apply MonoidHom.ext
    intro h
    apply Units.ext
    obtain ⟨b,hb⟩ := Ideal.Quotient.mkₐ_surjective k I (e.symm (MonoidAlgebra.of k H h))
    have hq : e (q b) = MonoidAlgebra.of k H h :=
      (congrArg e hb).trans (e.apply_symm_apply _)
    change (χ h : k) = 1
    rw [ev, ← hq, pull, hp]
    change A (e (q b)) = 1
    rw [hq, aug]

end
end Q484.CrystalFull
