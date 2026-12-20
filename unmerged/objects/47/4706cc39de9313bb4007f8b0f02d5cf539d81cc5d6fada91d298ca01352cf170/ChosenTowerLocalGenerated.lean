import Q484.HeightComplex.RankArchDiskLong
import Q484.HeightDisk.LongGroupEquiv
import Q484.HeightFull.Rank63JointCofinal
import Q484.HeightDisk.ZetaValue
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid Q484.Crystal Q484.Signed PowerSeries
open scoped Classical
set_option maxHeartbeats 2200000
variable {I F L : Type} [LinearOrder I] [Field F] [CharZero F] [DecidableEq F]
  [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]

theorem chosenTowerLocalGenerated (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (D : WeierstrassCurve.Affine F) [D.IsElliptic] (σ : F →+* L)
    (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (s4 : σ D.a₄ = -E.c₄/48) (s6 : σ D.a₆ = -E.c₆/864)
    (P : I → D.Point) (z t : I → L)
    (hz : ∀ i, ‖z i‖ ≤ ((p:ℝ)^6)⁻¹) (nz : ∀ i, z i ≠ 0)
    (hR : ∀ i, P i ≠ 0)
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (e q).val = longGroupPoint E W Z q.val)
    (ez : ∀ i, rankArchDiskLong D σ E d1 d2 d3 s4 s6 (P i) = (e ⟨z i,hz i⟩).val)
    (β : I → F) (value : ∀ i, σ (β i) = t i - longL E W Z (z i))
    (params : MarkParam I (PairIndex I) → L)
    (hzp : ∀ i, params (.inl (.inl (i,0))) = z i)
    (hβ : ∀ i, σ (β i) = t i - params (.inr i))
    (c₁ t₁ : I → F) (hc : ∀ i, c₁ i = (markedX (P i))⁻¹)
    (ht : ∀ i, t₁ i = markedY (P i)) :
    ∀ i, let q := params (.inl (.inl (i,0)))
      ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      (σ (c₁ i))⁻¹ = hValue (longX W⁻¹ Z E.b₂) q / q^2 ∧
      σ (t₁ i) = (-2)*hValue (ySeries (longX W⁻¹ Z E.b₂)) q / q^3 ∧
      params (.inr i) = q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ Z E.b₂))) q := by
  intro i q
  obtain ⟨inj,hx,hy⟩ := rankArchDiskLong_spec D σ E d1 d2 d3 s4 s6
  have x := hx _ (hR i)
  have y := hy _ (hR i)
  have eq := ez i
  rw [he] at eq
  change rankArchDiskLong D σ E d1 d2 d3 s4 s6 (P i) = longGroupPoint E W Z (z i) at eq
  unfold q
  rw [hzp,hc,ht,map_inv₀,inv_inv,x,y]
  refine ⟨hz i,nz i,?_,?_,sub_right_inj.mp ((hβ i).symm.trans (value i))⟩
  all_goals
    unfold longGroupPoint at eq
    split at eq
    · rw [eq]
      simp only [affineCoords,longPointY,longPointX]
      ring
    · exact (hR i (inj (eq.trans (map_zero _).symm))).elim
#print axioms chosenTowerLocalGenerated
end Q484.HeightFull

