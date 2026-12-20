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

theorem DirectionInjectiveActual.realized {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]} (incl : ℚ_[p] →ₐ[ℚ] L)
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (inj : DirectionInjectiveActual Wq q incl hhgt base points lifted)
    {W κ ν : Type} [AddCommGroup W] [Module L W]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (ω η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    {U V : Submodule ℚ MW} (c : Basis κ ℚ U) (c' : Basis ν ℚ V)
    (hu : U ≠ ⊥) (hv : V ≠ ⊥) (m n : L) (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ x y : W,
      (∀ z : W, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair c z m ↔ z = x) ∧
      (∀ z : W, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair c' z n ↔ z = y) ∧
      x ≠ 0 ∧ y ≠ 0 ∧ ((∃ t : L, t ≠ 0 ∧ x = t • y) ↔ U = V) := by
  obtain ⟨x,hx⟩ := regulatorPairing_exists (mordellLog q incl) (mordellHeight hhgt incl)
    ω η pair d hd pω pη pωη pηω c m
  obtain ⟨y,hy⟩ := regulatorPairing_exists (mordellLog q incl) (mordellHeight hhgt incl)
    ω η pair d hd pω pη pωη pηω c' n
  refine ⟨x,y,?_,?_,inj ω η e heω heη d hd pair pω pη pωη pηω c c' hu hv x y m n hm hn hx hy⟩
  · intro z
    exact ⟨fun hz => regulatorPairing.unique _ _ ω η pair c m e heω heη d hd pω pη pωη pηω hz hx,
      fun h => h.symm ▸ hx⟩
  · intro z
    exact ⟨fun hz => regulatorPairing.unique _ _ ω η pair c' n e heω heη d hd pω pη pωη pηω hz hy,
      fun h => h.symm ▸ hy⟩

#print axioms DirectionInjectiveActual.realized
end Q484.Signed
