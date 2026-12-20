import Q484.HeightFull.Rank63JointCofinal
import Q484.HeightFull.RankArchGeneratedPlaneValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height Q484.HeightDisk PowerSeries
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {K F L : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total) (c : K) (k : Fin E.degree)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (B : WeierstrassCurve.Affine ℤ)
local notation "D" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)

open Q484.Signed Q484.Crystal Q484.HeightGrid

theorem chosenTowerWindowBeta [NumberField K] [Algebra K ℂ]
    {I G : Type} [Fintype I] [LinearOrder I] [AddCommGroup G]
    (σ : F →+* L) (R₀ : PowerSeries ℚ_[p]) (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (q : (M).toAffine.Point →+ ℚ_[p]) (R : I → (M).toAffine.Point) (n : ℕ)
    (h : I → G →+ E.ambientPoints F) (r : G)
    (hb : ∀ i, rankArchTorusSectionBeta E e s c k (h i r) =
      -(1 / (markedOrbitS M (n • R i) : F)))
    (params : MarkParam I (PairIndex I) → L)
    (frame : ∀ j, params j = algebraMap ℚ_[p] L (rank63Frame B p R₀ l q R n j))
    (t : I → L) (ht₀ : ∀ i, params (.inl (.inl (i,1))) = t i) :
    ∀ i, σ (rankArchTorusSectionBeta E e s c k (h i r)) = t i - params (.inr i) := by
  intro i
  rw [hb,← ht₀,frame,frame]
  let χ := rank63Frame B p R₀ l q R n (.inr i)
  have h₁ : rank63Frame B p R₀ l q R n (.inl (.inl (i,1))) =
      χ - 1 / (markedOrbitS M (n • R i) : ℚ_[p]) := by
    rw [markedOrbitS,WeierstrassCurve.map_b₂]
    rfl
  rw [h₁,map_sub,map_div₀,map_one,map_ratCast,map_neg,map_div₀,map_one,map_ratCast]
  unfold χ
  ring
#print axioms chosenTowerWindowBeta
end Q484.HeightFull

