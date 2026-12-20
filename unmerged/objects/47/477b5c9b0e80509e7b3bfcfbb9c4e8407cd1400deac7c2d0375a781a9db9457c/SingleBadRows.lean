import Q484.SignedFull.SingleLocalBad
import Q484.SignedFull.SingleNodeHalf
import Q484.CompareFull.ExpandAlphabet
namespace Q484.HeightFull
open Q484.HeightGrid Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk Q484.Scales Filter
open Q484.JointCrystal Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem rankArchGeneratedSingleBadRows {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {J : I → Type} [∀ i, Fintype (J i)]
    (e : Fin d ≃ SingleCol I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {B K G C : Type} [AddCommGroup B] [AddCommGroup C]
      [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
      (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
      (hpN : ¬ p ∣ N) (n : ℕ) (R Q : G) (hQ : N • Q = R)
      (basis : killedBy N G ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (P : B →+ C) (inj : Function.Injective P)
      (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
      (size : Nat.card {a : C // N • a = 0} = N^2)
      (base : G →+ (I → B)) (mark : ∀ i, J i → B)
      (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z))
      (small : ∀ i, base R i ∈ D.comap P)
      (hn : N • (n • Q) = n • R),
    let ok := singleNodeRows e (n • R) (n • Q) hn basis β (manyNodeDoubleGood base mark)
    let π := fun i => (Pi.evalAddMonoidHom (fun _ : I => B) i).comp base
    let projection := fun i => rankArchTorusRow (π i) (D.comap P)
    ∃ (keep : Y → Prop) (except : Q484.CompareFull.BoundedFrequency d m → Finset Y),
      (∀ u, (except u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
      (∀ y, keep y → ok y.toAdd) ∧
      ∀ y, keep y → ∀ j : PairIndex I,
        projection j.val.1 (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) ≠ 0 := by
  filter_upwards [chosenTowerSingleHalf (K:=J) e,chosenTowerSingleLocalBad e] with m half localBad
  intro k hk nz N Y B K G C _ _ _ _ _ _ _ p _ _ hpN n R Q hQ basis β P inj D param size
  intro base mark row small hn ok π projection
  have ht (a : TorsionCoords I N) (i : I) : π i (basis.symm a).val = (β.symm (a.1 i)).val := by
    have h := row (basis.symm a)
    rw [basis.apply_symm_apply] at h
    rw [h]
    change base (basis.symm a).val i = (β.symm (β _)).val
    rw [β.symm_apply_apply]; rfl
  obtain ⟨bad,hb,hgood,_⟩ := half k hk (n • R) (n • Q) hn basis β base mark row
  obtain ⟨keep,exc,hc,hg,hz⟩ := localBad k hk p hpN n R Q hQ basis β P inj D param size π ht small
    (fun y => ok y.toAdd) bad hb hgood
  exact ⟨keep,fun _ => exc,fun _ => hc,fun _ => hg,fun y hy => (hz y hy).1,
    fun y hy j => (hz y hy).2 j.val.1⟩
#print axioms rankArchGeneratedSingleBadRows
end Q484.HeightFull
