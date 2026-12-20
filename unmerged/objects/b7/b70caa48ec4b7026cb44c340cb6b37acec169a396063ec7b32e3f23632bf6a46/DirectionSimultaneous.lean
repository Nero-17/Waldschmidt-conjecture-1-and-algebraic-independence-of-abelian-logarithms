import Q484.SignedDirection.DirectionInjectiveActual
import Q484.SignedDirection.DirectionPairExists
import Q484.SignedDirection.DirectionPairUnique
namespace Q484.Signed
open Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem DirectionInjectiveActual.simultaneous {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]} (incl : ℚ_[p] →ₐ[ℚ] L)
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (inj : DirectionInjectiveActual Wq q incl hhgt base points lifted)
    {W : Type} [AddCommGroup W] [Module L W]

    (ω η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    : ∃ R : Submodule ℚ MW → W,
      (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
        ω η pair (Module.finBasis ℚ U) (R U) 1) ∧
      (∀ U : Submodule ℚ MW, U ≠ ⊥ → R U ≠ 0) ∧
      (∀ {κ : Type} [Fintype κ] [DecidableEq κ] {U : Submodule ℚ MW}
        (c : Basis κ ℚ U), U ≠ ⊥ → ∀ x : W, ∀ m : L, m ≠ 0 →
        regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair c x m →
        ∃ t : L, t ≠ 0 ∧ x = t • R U) ∧
      ∀ U V : Submodule ℚ MW, U ≠ ⊥ → V ≠ ⊥ →
        ((∃ t : L, t ≠ 0 ∧ R U = t • R V) ↔ U = V) := by
  choose R hR using fun U : Submodule ℚ MW =>
    regulatorPairing_exists (mordellLog q incl) (mordellHeight hhgt incl)
      ω η pair d hd pω pη pωη pηω (Module.finBasis ℚ U) 1
  refine ⟨R, hR, ?_, ?_, ?_⟩
  · intro U hu
    exact (inj ω η e heω heη d hd pair pω pη pωη pηω _ _ hu hu _ _ _ _
      one_ne_zero one_ne_zero (hR U) (hR U)).1
  · intro κ _ _ U c hu x m hm hx
    exact (inj ω η e heω heη d hd pair pω pη pωη pηω c _ hu hu x _ m _
      hm one_ne_zero hx (hR U)).2.2.mpr rfl
  · intro U V hu hv
    exact (inj ω η e heω heη d hd pair pω pη pωη pηω _ _ hu hv _ _ _ _
      one_ne_zero one_ne_zero (hR U) (hR V)).2.2

#print axioms DirectionInjectiveActual.simultaneous
end Q484.Signed
