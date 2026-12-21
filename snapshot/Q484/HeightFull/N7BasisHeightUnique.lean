import Q484.Height.BernardiBranch
import Q484.Height.BernardiLogValue
import Q484.Height.BernardiRegular
import Q484.Height.BernardiUniqueGlobal
import Q484.HeightFull.Coordinates

namespace Q484.HeightFull
open Q484.Height Q484.Mixed

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]

theorem n7BasisHeightUnique (x : G → ℚ) (σ : G → ℚ_[p])
    {l l' : ℚ_[p]ˣ →* Multiplicative ℚ_[p]} {h h' : G → ℚ_[p]}
    (hl : NormalizedLog p (RingHom.id ℚ_[p]) l)
    (hl' : NormalizedLog p (RingHom.id ℚ_[p]) l')
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) x σ) h)
    (hh' : BernardiNormalized (bernardiHeight (bernardiLogValue l') x σ) h') :
    l = l' ∧ h = h' := by
  have e := (bernardi_log_exists_unique p).unique hl hl'
  subst l'
  exact ⟨rfl, hh.unique hh'⟩

theorem n7BasisHeightPencil {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℚ_[p] V]
    (P : I → G) (lift : G → V) (q h : G → ℚ_[p])
    (basis : Module.Basis I ℚ_[p] V) (hb : ∀ i, basis i = lift (P i))
    (B : LinearMap.BilinForm ℚ_[p] V) (linear : V →ₗ[ℚ_[p]] ℚ_[p])
    (polar : ∀ a b, B (lift a) (lift b) = heightPolar h a b)
    (eval : ∀ a, linear (lift a) = q a) :
    LinearMap.BilinForm.toMatrix basis B =
      Matrix.of (fun i j => heightPolar h (P i) (P j)) ∧
    (fun i => linear (basis i)) = q ∘ P ∧
    ∀ c : ℚ_[p], (LinearMap.BilinForm.toMatrix basis B +
      c • Matrix.vecMulVec (fun i => linear (basis i)) (fun i => linear (basis i))).det =
      (Matrix.of (fun i j => heightPolar h (P i) (P j)) +
        c • Matrix.vecMulVec (q ∘ P) (q ∘ P)).det := by
  have m : LinearMap.BilinForm.toMatrix basis B =
      Matrix.of (fun i j => heightPolar h (P i) (P j)) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, hb, polar, Matrix.of_apply]
  have v : (fun i => linear (basis i)) = q ∘ P := by
    funext i
    exact (congrArg linear (hb i)).trans (eval (P i))
  exact ⟨m, v, fun c => by rw [m, v]⟩

#print axioms n7BasisHeightUnique
#print axioms n7BasisHeightPencil
end Q484.HeightFull
