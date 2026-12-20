import Q484.Geometry.NumberLocal
import Q484.HeightFull.LongFiniteIndex
import Q484.HeightComplex.RankArchDiskLongJet
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Geometry PowerSeries WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [CompleteSpace L] [IsUltrametricDist L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (M : WeierstrassCurve K) [M.IsElliptic]
local notation "τ" => algebraMap K L

theorem chosenJinIndex (H : AddSubgroup (M.map τ).toAffine.Point)
    (bound : ∀ P : (M.map τ).toAffine.Point, P ∈ H ↔
      P = 0 ∨ ∃ (x y : L) (h : (M.map τ).toAffine.Nonsingular x y),
        P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ∣ n → ∀ P : M.toAffine.Point,
      jetPointMap M τ (n • P) ∈ H := by
  let F := numberLocal p K L
  let E := M.map (algebraMap K F)
  letI : E.IsElliptic := by
    constructor
    unfold E
    rw [WeierstrassCurve.map_Δ]
    exact M.isUnit_Δ.map _
  let j : E.toAffine.Point →+ (M.map τ).toAffine.Point := jetPointMap E (algebraMap F L)
  have hj : Function.Injective j := jetPointMap_inj E (algebraMap F L)
  letI : ProperSpace F := numberLocal_proper p K L
  letI : Finite (E.toAffine.Point ⧸ H.comap j) :=
    longQuotientFinite E.toAffine (H.comap j) ((p:ℝ)^12) (by positivity) (by
      intro x y h hn
      apply le_of_not_ge
      intro hx
      apply hn
      apply (bound (j (.some x y h))).mpr
      right
      refine ⟨algebraMap F L x,algebraMap F L y,?_,?_,hx⟩
      · exact (WeierstrassCurve.Affine.map_nonsingular _).mpr h
      · rfl)
  letI := Fintype.ofFinite (E.toAffine.Point ⧸ H.comap j)
  refine ⟨Fintype.card (E.toAffine.Point ⧸ H.comap j),Fintype.card_pos,?_⟩
  rintro n ⟨a,rfl⟩ P
  have mem : Fintype.card (E.toAffine.Point ⧸ H.comap j) • jetPointMap M (algebraMap K F) P ∈ H.comap j := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' (H.comap j) (_ • _) = 0
    rw [map_nsmul,card_nsmul_eq_zero]
  have comp : j (jetPointMap M (algebraMap K F) P) = jetPointMap M τ P := by
    cases P <;> rfl
  rw [Nat.mul_comm,mul_smul,map_nsmul,map_nsmul,← comp,← map_nsmul]
  exact H.nsmul_mem mem a

#print axioms chosenJinIndex
end Q484.HeightFull
