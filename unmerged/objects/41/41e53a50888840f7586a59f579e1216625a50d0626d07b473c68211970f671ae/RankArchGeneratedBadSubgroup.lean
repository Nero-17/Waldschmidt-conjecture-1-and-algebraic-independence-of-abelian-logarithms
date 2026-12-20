import Q484.HeightFull.ChosenTowerLocalBad
import Q484.HeightFull.ChosenTowerDoubleHalf
import Q484.CompareFull.ExpandAlphabet
namespace Q484.HeightFull
open Q484.HeightGrid Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk Q484.Scales Filter
open Q484.JointCrystal Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem rankArchGeneratedBadSubgroup {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    (e : Fin d ≃ Col I (PairIndex I)) :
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
      (π : I → G →+ B)
      (ht : ∀ (a : TorsionCoords I N) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
      (small : ∀ i, π i R ∈ D.comap P)
      (ok : (Fin d → ZMod N) → Prop) (bad : Finset Y)
      (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y)
      (hg : ∀ y ∉ bad, ok y.toAdd),
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let q : U := ⟨Q,(show AddSubgroup.zmultiples Q ≤ U from le_sup_left) (AddSubgroup.mem_zmultiples Q)⟩
    let lab := rankArchTorusBasis U (show killedBy N G ≤ U from le_sup_right) basis
    let base := AddMonoidHom.pi (fun i => (π i).comp U.subtype)
    let projection := fun i => rankArchTorusRow (π i) (D.comap P)
    (∀ y, ok y → ∀ i, base (orbitMarkedPoint (n • q) lab (y ∘ e.symm)) i ≠ 0) →
    ∃ (keep : Y → Prop) (except : Q484.CompareFull.BoundedFrequency d m → Finset Y),
      (∀ u, (except u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
      (∀ y, keep y → ok y.toAdd) ∧
      (∀ y, keep y → ∀ i, π i (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)) ≠ 0) ∧
      ∀ y, keep y → ∀ j : PairIndex I,
        projection j.val.1 (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)) ≠ 0 := by
  filter_upwards [chosenTowerLocalBad e] with m localBad
  intro k hk nz N Y B K G C _ _ _ _ _ _ _ p _ _ hpN n R Q hQ basis β P inj D param size
  intro π ht small ok bad hb hg U q lab base projection hn
  obtain ⟨keep,exc,hc,hgood,hz⟩ := localBad k hk p hpN n R Q hQ basis β P inj D param size π ht small
    (fun y => ok y.toAdd) bad hb hg
  exact ⟨keep,fun _ => exc,fun _ => hc,fun _ => hgood,fun y hy => (hz y hy).1,
    fun y hy i => hn y.toAdd (hz y hy).1 i,fun y hy j => (hz y hy).2 j.val.1⟩
#print axioms rankArchGeneratedBadSubgroup
end Q484.HeightFull
