import Q484.Crystal.Cech
import Q484.Crystal.ExceptionNeroSpecialN7GoodClass23

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
variable {k A B C D E F : Type*} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
  [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  (d : A →ₗ[k] B) (δ : B →ₗ[k] C) (hd : ∀ x, δ (d x) = 0)
  (e : D →ₗ[k] E) (ε : E →ₗ[k] F) (he : ∀ x, ε (e x) = 0)

theorem specialN7CechKill23 (u : A) :
    (cechBoundaries d δ hd).mkQ ((d.codRestrict (LinearMap.ker δ) hd) u) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (cechBoundaries d δ hd)).mpr
  exact ⟨u, rfl⟩

theorem specialN7CechInduced23
    (chain : LinearMap.ker ε →ₗ[k] LinearMap.ker δ)
    (degreeZero : D →ₗ[k] A)
    (square : ∀ x, (chain ((e.codRestrict (LinearMap.ker ε) he) x)).val =
      d (degreeZero x)) :
    ∃ h : (LinearMap.ker ε ⧸ cechBoundaries e ε he) →ₗ[k]
      (LinearMap.ker δ ⧸ cechBoundaries d δ hd),
      ∀ z, h ((cechBoundaries e ε he).mkQ z) =
        (cechBoundaries d δ hd).mkQ (chain z) := by
  let read := (cechBoundaries d δ hd).mkQ.comp chain
  have kill : cechBoundaries e ε he ≤ LinearMap.ker read := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (cechBoundaries d δ hd).mkQ
      (chain ((e.codRestrict (LinearMap.ker ε) he) x)) = 0
    have hx : chain ((e.codRestrict (LinearMap.ker ε) he) x) =
        (d.codRestrict (LinearMap.ker δ) hd) (degreeZero x) := Subtype.ext (square x)
    rw [hx]
    exact specialN7CechKill23 d δ hd _
  exact ⟨(cechBoundaries e ε he).liftQ read kill, fun _ => rfl⟩

#print axioms specialN7CechInduced23
end
end Q484.Crystal.NeroFirstCopy
