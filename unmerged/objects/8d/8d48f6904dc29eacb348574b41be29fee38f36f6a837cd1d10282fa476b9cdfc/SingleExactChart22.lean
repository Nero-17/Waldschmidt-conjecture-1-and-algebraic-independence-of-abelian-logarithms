import Q484.SignedFull.SingleLocalBad
import Q484.SignedFull.SingleNodeHalf
import Q484.SignedFull.SingleChartReceiver
namespace Q484.HeightFull
open Q484.HeightGrid Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk Q484.Scales Filter
open Q484.JointCrystal Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem rankArchSingleExactChart {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {J : I → Type} [∀ i, Fintype (J i)]
    (e : Fin d ≃ SingleCol I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {B G : Type} [AddCommGroup B] [AddCommGroup G]
      (n : ℕ) (R Q : G) (hQ : N • Q = R)
      (basis : killedBy N G ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (base : G →+ (I → B)) (mark : ∀ i, J i → B)
      (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z)),
    let hn : N • (n • Q) = n • R := (smul_comm N n Q).trans (congrArg (n • ·) hQ)
    let ok := singleNodeRows e (n • R) (n • Q) hn basis β (manyNodeDoubleGood base mark)
    let π := fun i => (Pi.evalAddMonoidHom (fun _ : I => B) i).comp base
    ∃ chart : Finset Y,
      (∀ y, y ∈ chart ↔ ¬ok y.toAdd) ∧
      chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y ∧
      (∀ y ∉ chart, ok y.toAdd) ∧
      (∀ perm : Equiv.Perm Y, ∃ arch : Finset Y, chart ⊆ arch ∧
        (arch \ chart).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
        arch.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
        ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (r : ZMod N ≃+ ZMod N),
          ∀ y ∉ arch, ∀ i, chosenGeneratorBase β'
            (chosenBasisChange β β' r (((perm y).toAdd ∘ e.symm) ∘ collapseCol)) i ≠ 0) ∧
      ∀ {K C : Type} [AddCommGroup C]
        [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
        (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
        (hpN : ¬ p ∣ N) (P : B →+ C) (inj : Function.Injective P)
        (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
        (size : Nat.card {a : C // N • a = 0} = N^2)
        (small : ∀ i, base R i ∈ D.comap P),
      ∃ except : Finset Y, chart ⊆ except ∧
        except.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
        ∀ y ∉ except, ∀ i, rankArchTorusRow (π i) (D.comap P)
          (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) ≠ 0 := by
  filter_upwards [chosenTowerSingleHalf (K:=J) e,singleChartBudget e,
    chosenTowerSingleLocalBad e] with m half budget localBad
  intro k hk nz N Y B G _ _ n R Q hQ basis β base mark row hn ok π
  obtain ⟨old,hbold,valid,_⟩ := half k hk (n • R) (n • Q) hn basis β base mark row
  let chart := Finset.univ.filter (fun y : Y => ¬ok y.toAdd)
  have heq (y : Y) : y ∈ chart ↔ ¬ok y.toAdd := by simp [chart]
  have sub : chart ⊆ old := by
    intro y hy
    by_contra ho
    exact (heq y).mp hy (valid y ho)
  have hb := (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans hbold
  have hgood : ∀ y ∉ chart, ok y.toAdd := fun y hy => by
    by_contra h
    exact hy ((heq y).mpr h)
  refine ⟨chart,heq,hb,hgood,?_,?_⟩
  · intro perm
    obtain ⟨bad,count,hc,good⟩ := budget k hk β perm
    refine ⟨chart ∪ bad,Finset.subset_union_left,?_,?_,?_⟩
    · have sub : (chart ∪ bad) \ chart ⊆ bad := by
        intro y hy
        obtain ⟨h,hc'⟩ := Finset.mem_sdiff.mp hy
        exact (Finset.mem_union.mp h).resolve_left hc'
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans count
    · refine (Nat.mul_le_mul_right _ (Finset.card_union_le chart bad)).trans ?_
      linarith only [hb,hc]
    intro β' r y hy i
    rw [chosenBasisChange_base]
    exact good β y (fun h => hy (Finset.mem_union_right _ h)) i
  intro K C _ _ _ _ _ p _ _ hpN P inj D param size small
  have ht (a : TorsionCoords I N) (i : I) : π i (basis.symm a).val = (β.symm (a.1 i)).val := by
    have h := row (basis.symm a)
    rw [basis.apply_symm_apply] at h
    rw [h]
    change base (basis.symm a).val i = (β.symm (β _)).val
    rw [β.symm_apply_apply]; rfl
  obtain ⟨keep,exc,hc,hg,hz⟩ := localBad k hk p hpN n R Q hQ basis β P inj D param size π ht small
    (fun y => y ∉ chart) chart hb (fun _ h => h)
  refine ⟨exc,?_,hc,fun y hy => (hz y (hg y hy).2).2⟩
  intro y hy
  by_contra h
  exact (hg y h).1 hy

#print axioms rankArchSingleExactChart
end Q484.HeightFull
