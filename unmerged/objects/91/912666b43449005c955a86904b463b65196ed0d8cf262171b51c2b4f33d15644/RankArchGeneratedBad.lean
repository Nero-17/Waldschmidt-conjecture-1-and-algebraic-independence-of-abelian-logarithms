import Q484.HeightFull.ChosenTowerLocalBad
import Q484.CompareFull.ExpandAlphabet
import Q484.HeightFull.RankArchGeneratedLaws
import Q484.HeightFull.RankStopTowerAssemble
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.HeightDisk PowerSeries
open Q484.Main Q484.HeightComplex Q484.CrystalFull
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
attribute [local instance] sectionAlgebra
open Q484.Scales Q484.Signed Q484.Signed.Direct Q484.Readout Q484.Division Q484.Upper Q484.FourierCut Filter
set_option backward.isDefEq.respectTransparency true

theorem rankArchGeneratedBad {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    (perm : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {K F L G B : Type} [Field K] [NumberField K] [NormedField F] [NumberField F]
      [Algebra K F] [NontriviallyNormedField L] [CharZero L]
      [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G] [AddCommGroup B]
      (g₂ g₃ : K) (φ : B ≃+ ((markedShort g₂ g₃).baseChange F).Point)
      (Q : G) (π : I → G →+ B)
      (coords : killedBy N B ≃+ ZMod N × ZMod N)
      (basis : killedBy N G ≃+ TorsionCoords I N)
      (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
      (R : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G)) (hQ : N • Q = R.val)
      (σ : F →+* L)
      (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
      (M₀ : WeierstrassCurve F) [M₀.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
      [(M₀.map σ).IsElliptic]
      (z : I → L) (hz : ∀ i, ‖z i‖ ≤ ((prime:ℝ)^6)⁻¹)
      (H : AddSubgroup (M₀.map σ).toAffine.Point) (e : parameterDisk prime L ≃+ H)
      (s4 : σ ((markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄/48)
      (s6 : σ ((markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆/864)
      (ez : ∀ i, rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ)
        (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
        (φ (π i R.val)) = (e ⟨z i,hz i⟩).val)
      (cop : ¬ prime ∣ N)
      (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
      (n : ℕ) (ok : (Fin d → ZMod N) → Prop) (bad : Finset Y)
      (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y)
      (hg : ∀ y ∉ bad, ok y.toAdd),
    let P := rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
    let H₁ := H.comap (P.comp φ.toAddMonoidHom)
    let projection₁ := fun i => rankArchTorusRow (π i) H₁
    ∃ (keep : Y → Prop) (except : Q484.CompareFull.BoundedFrequency d m → Finset Y),
      (∀ u, (except u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
      (∀ y, keep y → ok y.toAdd) ∧
      ∀ y₀ : Multiplicative (Fin d → ZMod N), keep y₀ → ∀ j : PairIndex I,
        projection₁ j.val.1 (orbitMarkedPoint (n • Q) basis (y₀.toAdd ∘ perm.symm)) ≠ 0 := by
  filter_upwards [chosenTowerLocalBad perm] with m localBad
  intro k hk nz N Y K F L G B _ _ _ _ _ _ _ _ _ _ _ g₂ g₃ φ Q π coords basis hbetti R hQ σ
  intro prime _ _ M₀ _ _ _ z hz H e s4 s6 ez cop size n ok bad hb hg P H₁ projection₁
  have inj := (rankArchDiskLong_spec ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ)
    (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6).1
  have small (i : I) : π i R.val ∈ H₁ := by
    change P (φ (π i R.val)) ∈ H
    rw [ez i]
    exact (e ⟨z i,hz i⟩).property
  obtain ⟨keep,except,hcard,good,hnz⟩ := localBad k hk prime cop n R.val Q hQ basis coords
    (P.comp φ.toAddMonoidHom) (inj.comp φ.injective) H e size π hbetti small
    (fun y => ok y.toAdd) bad hb hg
  exact ⟨keep,fun _ => except,fun _ => hcard,fun _ => good,fun y hy => (hnz y hy).1,
    fun y hy j => (hnz y hy).2 j.val.1⟩

#print axioms rankArchGeneratedBad
end Q484.HeightFull

