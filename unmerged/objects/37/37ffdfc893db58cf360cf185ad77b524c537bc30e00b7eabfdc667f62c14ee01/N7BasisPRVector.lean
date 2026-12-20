import Q484.HeightFull.N7BasisPRMordell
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

theorem n7BasisPRVector [Nonempty Idx]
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
    reg = ((-2/d)^Fintype.card Idx / m^2) • (incl (r false) • ω + incl (r true) • η) := by
  have hPR := n7BasisPRMordell base points lifted q hh incl basis hb B linear polar eval r pencil
    ω η reg e hω hη pair d m hd pω pη pωη pηω hp
  apply e.injective
  rw [map_smul, map_add, map_smul, map_smul, hω, hη]
  funext i
  fin_cases i
  · simpa [Pi.smul_apply, smul_eq_mul] using hPR.1
  · simpa [Pi.smul_apply, smul_eq_mul] using hPR.2
#print axioms n7BasisPRVector
end Q484.HeightFull
