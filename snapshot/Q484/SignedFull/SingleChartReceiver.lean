import Q484.SignedFull.SingleLocalBad
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem singleChartReceiver {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    (e : Fin d ≃ SingleCol I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {B : Type} [AddCommGroup B] (β : killedBy N B ≃+ ZMod N × ZMod N) (perm : Equiv.Perm Y),
    ∃ chart : Finset Y,
      chart.card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
      chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y ∧
      (∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (r : ZMod N ≃+ ZMod N),
        ∀ y ∉ chart, ∀ i, chosenGeneratorBase β'
          (chosenBasisChange β β' r (((perm y).toAdd ∘ e.symm) ∘ collapseCol)) i ≠ 0) ∧
    ∀ {K G C : Type} [AddCommGroup C]
      [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
      (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
      (hpN : ¬ p ∣ N) (n : ℕ) (R Q : G) (hQ : N • Q = R)
      (basis : killedBy N G ≃+ TorsionCoords I N)

      (P : B →+ C) (inj : Function.Injective P)
      (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
      (size : Nat.card {a : C // N • a = 0} = N^2)
      (π : I → G →+ B)
      (ht : ∀ (a : TorsionCoords I N) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
      (small : ∀ i, π i R ∈ D.comap P),
    let proj := fun i => rankArchTorusRow (π i) (D.comap P)
    ∃ except : Finset Y, chart ⊆ except ∧
      except.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ y ∉ except, ∀ i, proj i (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) ≠ 0 := by
  filter_upwards [singleChartBudget e,chosenTowerSingleLocalBad e] with m del recv
  intro k hk nz N Y B _ β perm
  obtain ⟨chart,count,half,good⟩ := del k hk β perm
  refine ⟨chart,count,half,?_,?_⟩
  · intro β' r y hy i
    rw [chosenBasisChange_base]
    exact good β y hy i
  intro K G C _ _ _ _ _ _ p _ _ hpN n R Q hQ basis P inj D param size π ht small proj
  obtain ⟨keep,except,bound,out,inside⟩ := recv k hk p hpN n R Q hQ basis β P inj D param size π ht small
    (fun y => y ∉ chart) chart half (fun _ h => h)
  refine ⟨except,?_,bound,fun y hy => (inside y (out y hy).2).2⟩
  intro y hy
  by_contra h
  exact (out y h).1 hy

#print axioms singleChartReceiver
end Q484.HeightGrid
