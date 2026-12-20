import Q484.SignedDirection.MordellInjective
import Q484.SignedDirection.Rational
import Q484.SignedDirection.Lift
namespace Q484.Signed
open Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem bernardi_regulator_injective {L W κ ν : Type} (p : ℕ) [Fact p.Prime]
    [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (q : Wq.Point →+ ℚ_[p]) (height : Wq.Point → ℚ_[p]) (incl : ℚ_[p] →ₐ[ℚ] L)
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (fine : ∀ P : Fin (finrank ℚ MW) → Wq.Point, LinearIndependent ℤ P →
      AlgebraicIndependent ℚ (incl ∘ Sum.elim (fun i => q (P i)) (bernardiGridHeight height P)))
    (ω η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    {U V : Submodule ℚ MW} (c : Basis κ ℚ U) (c' : Basis ν ℚ V)
    (hu : U ≠ ⊥) (hv : V ≠ ⊥) (x y : W) (m n : L) (hm : m ≠ 0) (hn : n ≠ 0)
    (hr : regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair c x m) (hr' : regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair c' y n) :
    x ≠ 0 ∧ y ≠ 0 ∧ ((∃ t : L, t ≠ 0 ∧ x = t • y) ↔ U = V) := by
  obtain ⟨base,points,lifted,free,_⟩ := mordell_free_lifts Wq.Point
  exact mordell_regulator_injective Wq p base points lifted _ _ (mordellHeight_symm hhgt incl)
    q height incl (mordellLog_basis q incl base points lifted)
    (mordellHeight_basis hhgt incl base points lifted) (fine _ free)
    ω η e heω heη d hd pair pω pη pωη pηω c c' hu hv x y m n hm hn hr hr'

#print axioms bernardi_regulator_injective
end Q484.Signed
