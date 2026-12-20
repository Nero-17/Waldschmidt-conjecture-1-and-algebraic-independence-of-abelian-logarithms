import Q484.SignedDirection.Polarization
import Q484.SignedDirection.ActualFine
import Q484.SignedFull.MordellComparison
namespace Q484.Signed
open Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem mordell_regulator_injective {L W κ ν : Type} (p : ℕ) [Fact p.Prime]
    [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (Q : MW →ₗ[ℚ] L) (T : MW →ₗ[ℚ] MW →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (q : Wq.Point →+ ℚ_[p]) (height : Wq.Point → ℚ_[p]) (incl : ℚ_[p] →ₐ[ℚ] L)
    (hq : ∀ i, Q ((mordell_basis Wq.Point base points lifted).choose i) = incl (q ((fun i => points (finCongr (mordell_finrank Wq.Point) i)) i)))
    (hT : ∀ i j, T ((mordell_basis Wq.Point base points lifted).choose i) ((mordell_basis Wq.Point base points lifted).choose j) = incl (heightPolar height ((fun i => points (finCongr (mordell_finrank Wq.Point) i)) i) ((fun i => points (finCongr (mordell_finrank Wq.Point) i)) j)))
    (fine : AlgebraicIndependent ℚ
      (incl ∘ Sum.elim (fun i => q ((fun i => points (finCongr (mordell_finrank Wq.Point) i)) i)) (bernardiGridHeight height (fun i => points (finCongr (mordell_finrank Wq.Point) i)))))
    (ω η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    {U V : Submodule ℚ MW} (c : Basis κ ℚ U) (c' : Basis ν ℚ V)
    (hu : U ≠ ⊥) (hv : V ≠ ⊥) (x y : W) (m n : L) (hm : m ≠ 0) (hn : n ≠ 0)
    (hr : regulatorPairing Q T ω η pair c x m) (hr' : regulatorPairing Q T ω η pair c' y n) :
    x ≠ 0 ∧ y ≠ 0 ∧ ((∃ t : L, t ≠ 0 ∧ x = t • y) ↔ U = V) := by
  have hi := directionEntries_of_actual_height (fun i => points (finCongr (mordell_finrank Wq.Point) i)) q height incl Q T hs (mordell_basis Wq.Point base points lifted).choose hq hT fine
  exact rawPR_injective Q T ω η pair c c' hs e heω heη d hd pω pη pωη pηω (mordell_basis Wq.Point base points lifted).choose hi
    hu hv x y m n hm hn (regulatorPairing.raw Q T ω η pair hs c x m hr)
    (regulatorPairing.raw Q T ω η pair hs c' y n hr')

#print axioms mordell_regulator_injective
end Q484.Signed
