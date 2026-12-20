import Q484.HeightFull.LongDivision
import Q484.HeightFull.OrbitMarkIntegral
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
open MarkedProjection
variable {M : I → Type} [∀ i, Fintype (M i)] (pts : ∀ i, M i → B)
open Q484.HeightDisk
theorem orbitMarkDivision (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted pts))
    (hn : ‖(N:K)‖ = 1) (a : OrbitMarkIndex M)
    (l : ℕ) [hl : Fact l.Prime] [NormedAlgebra ℚ_[l] K]
    (H : AddSubgroup W.Point) (u : parameterDisk l K ≃+ H)
    (rangeH : ∀ P : W.Point, P ∈ H ↔ P = 0 ∨
      ∃ (x y : K) (h : W.Nonsingular x y), P = .some x y h ∧ (l:ℝ)^12 ≤ ‖x‖) :
    let Y := emb (orbitMarkFamily pts (orbitShiftActual e Q basis β p t z) a)
    Y ∉ H ∧ (N • Y ∈ H → ∃! q : parameterDisk l K,
      N • (Y - (u q).val) = 0 ∧ Y - (u q).val ≠ 0) := by
  intro Y
  have h : Y ≠ 0 ∧ ‖affineCoords W Y false‖ ≤ 1 :=
    orbitMarkFamily_integral e Q basis β p t W emb pts z hz hn a
  have outside : Y ∉ H := by
    intro hy
    obtain ⟨x,y,hxy,eq,big⟩ := ((rangeH Y).mp hy).resolve_left h.1
    have small := h.2
    rw [eq] at small
    have hl1 : 1 < (l:ℝ) := by exact_mod_cast hl.out.one_lt
    exact (one_lt_pow₀ hl1 (by decide : (12:ℕ) ≠ 0)).not_ge (big.trans small)
  have cop : ¬ l ∣ N := by
    rw [← map_natCast (algebraMap ℚ_[l] K) N,norm_algebraMap'] at hn
    exact hl.out.coprime_iff_not_dvd.mp (Padic.norm_natCast_eq_one_iff.mp hn)
  exact ⟨outside,fun hs => longDivision l H u N cop Y hs outside⟩
end
#print axioms orbitMarkDivision
end Q484.Height

