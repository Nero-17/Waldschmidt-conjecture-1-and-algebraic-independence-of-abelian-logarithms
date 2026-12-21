import Q484.HeightFull.N7BasisPRCoordinates
import Q484.HeightFull.N7BasisHeightUnique
import Q484.SignedDirection.Rational

namespace Q484.HeightFull
open Q484.Signed Q484.Height Module
open scoped TensorProduct Matrix

variable {G L W : Type} [AddCommGroup G] [Module.Finite ℤ G] [Field L] [CharZero L]
    [AddCommGroup W] [Module L W] {p : ℕ} [Fact p.Prime]
local notation "MW" => (ℚ ⊗[ℤ] G)
local notation "Idx" => (Fin (finrank ℚ MW))
local notation "Vp" => (ℚ_[p] ⊗[ℤ] G)

theorem n7BasisPRMordell [Nonempty Idx]
    (base : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
    (points : Fin (finrank ℤ G) → G)
    (lifted : ∀ i, (Submodule.torsion ℤ G).mkQ (points i) = base i)
    (q : G →+ ℚ_[p]) {b h : G → ℚ_[p]} (hh : BernardiNormalized b h)
    (incl : ℚ_[p] →ₐ[ℚ] L)
    (basis : Basis Idx ℚ_[p] Vp)
    (hb : ∀ i, basis i = (1 : ℚ_[p]) ⊗ₜ[ℤ] points (finCongr (mordell_finrank G) i))
    (B : LinearMap.BilinForm ℚ_[p] Vp) (linear : Vp →ₗ[ℚ_[p]] ℚ_[p])
    (polar : ∀ a b : G, B (1 ⊗ₜ[ℤ] a) (1 ⊗ₜ[ℤ] b) = heightPolar h a b)
    (eval : ∀ a : G, linear (1 ⊗ₜ[ℤ] a) = q a)
    (r : Bool → ℚ_[p])
    (pencil : ∀ z : ℚ_[p], r false - z * r true =
      (LinearMap.BilinForm.toMatrix basis B +
        z • Matrix.vecMulVec (fun i => linear (basis i)) (fun i => linear (basis i))).det)
    (ω η reg : W) (e : W ≃ₗ[L] (Fin 2 → L))
    (hω : e ω = ![1,0]) (hη : e η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L) (d m : L) (hd : d ≠ 0)
    (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    (hp : regulatorPairing (mordellLog q incl) (mordellHeight hh incl) ω η pair
      ((mordell_basis G base points lifted).choose.map (Submodule.topEquiv).symm) reg m) :
    e reg 0 = ((-2/d) ^ Fintype.card Idx / m^2) * incl (r false) ∧
    e reg 1 = ((-2/d) ^ Fintype.card Idx / m^2) * incl (r true) := by
  let P := fun i : Idx => points (finCongr (mordell_finrank G) i)
  have det := (n7BasisHeightPencil P (fun x => (1 : ℚ_[p]) ⊗ₜ[ℤ] x) q h
    basis hb B linear polar eval).2.2
  let u := (mordell_basis G base points lifted).choose
  refine n7BasisPRCoordinates (mordellLog q incl) (mordellHeight hh incl)
    (mordellHeight_symm hh incl) (u.map (Submodule.topEquiv).symm)
    ω η reg e hω hη pair d m hd pω pη pωη pηω hp (fun i => incl (r i)) ?_
  have all (z : ℚ_[p]) :
      incl (r false) - incl z * incl (r true) =
      ((Matrix.of fun i j => mordellHeight hh incl (u i) (u j)) +
        incl z • Matrix.vecMulVec (fun i => mordellLog q incl (u i))
          (fun i => mordellLog q incl (u i))).det := by
    rw [← map_mul, ← map_sub, pencil z, det z]
    rw [show ∀ M : Matrix Idx Idx ℚ_[p], incl M.det = (M.map incl).det from
      fun M => incl.toRingHom.map_det M]
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, map_add, map_mul, Function.comp_apply, u,
      mordellHeight_basis hh incl base points lifted, mordellLog_basis q incl base points lifted, P]
  intro z hz
  rcases hz with rfl | rfl
  · have a := all 0
    rw [map_zero] at a
    exact a
  · have a := all 1
    rw [map_one] at a
    exact a

#print axioms n7BasisPRMordell
end Q484.HeightFull
