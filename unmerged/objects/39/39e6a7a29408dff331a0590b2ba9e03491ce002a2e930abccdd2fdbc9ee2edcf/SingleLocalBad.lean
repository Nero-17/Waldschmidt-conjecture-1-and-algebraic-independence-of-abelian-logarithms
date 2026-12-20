import Q484.SignedFull.SingleChartBudget
import Q484.SignedFull.AxisSinglePerm
import Q484.HeightFull.ChosenTowerBad
import Q484.HeightFull.RankStopTowerProj

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem chosenTowerSingleLocalBad {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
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
      (π : I → G →+ B)
      (ht : ∀ (a : TorsionCoords I N) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
      (small : ∀ i, π i R ∈ D.comap P)
      (ok : Y → Prop) (bad : Finset Y)
      (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y)
      (hg : ∀ y ∉ bad, ok y),
    let proj := fun i => rankArchTorusRow (π i) (D.comap P)
    ∃ (keep : Y → Prop) (except : Finset Y),
      except.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      (∀ y ∉ except, ok y ∧ keep y) ∧
      ∀ y, keep y → ok y ∧ ∀ i, proj i (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) ≠ 0 := by
  filter_upwards [singleChartBudget e] with m del
  intro k hk nz N Y B K G C _ _ _ _ _ _ _ p _ _ hpN n R Q hQ basis β P inj D param size π ht small ok bad hb hg proj
  obtain ⟨r,q,_,_,_,ht',hinj,_,horbit,rr,hrr⟩ :=
    rankStopTowerProj p hpN n R Q hQ basis β P inj D param size π ht small
  obtain ⟨shift,forward,_⟩ := axisSinglePerm e rr 0 (fun _ _ _ => 0)
  obtain ⟨chart,_,hhalf,good⟩ := del k hk β shift
  let keep := fun y : Y => ok y ∧ y ∉ chart
  refine ⟨keep,bad ∪ chart,?_,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (Finset.card_union_le bad chart)).trans ?_
    linarith only [hb,hhalf]
  · intro y hy
    have h := hg y (fun h => hy (Finset.mem_union_left _ h))
    exact ⟨h,h,fun h => hy (Finset.mem_union_right _ h)⟩
  intro y hy
  refine ⟨hy.1,fun i hz => good β y hy.2 (.inl i) ?_⟩
  let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
  let lab := rankArchTorusBasis U (show killedBy N G ≤ U from le_sup_right) basis
  let inc := QuotientAddGroup.mk' (D.comap P)
  have hrow : proj i (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) =
      inc (chosenGeneratorBase β (((shift y).toAdd ∘ e.symm) ∘ collapseCol) (.inl i)) := by
    rw [← horbit]
    let row := (proj i).comp U.subtype
    let t := (columnSplit I N ((y.toAdd ∘ e.symm) ∘ collapseCol)).1
    change row (t.1.val • q + (lab.symm t.2).val) =
      inc (β.symm ((columnSplit I N (((shift y).toAdd ∘ e.symm) ∘ collapseCol)).1.2.1 i)).val
    have hs := forward y
    dsimp only at hs
    rw [hs, map_add, map_nsmul]
    have hq : row q = inc (β.symm (rr i)).val := hrr i
    have ht₀ : row (lab.symm t.2).val = inc (β.symm (t.2.1 i)).val := ht' t.2 i
    rw [hq,ht₀]
    change t.1.val • inc (β.symm (rr i)).val + inc (β.symm (t.2.1 i)).val =
      inc (β.symm (t.2.1 i + t.1 • rr i)).val
    have heq : t.1 • rr i = t.1.val • rr i := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
    rw [heq,map_add,map_nsmul,AddSubgroup.coe_add,AddSubgroup.coe_nsmul,map_add,map_nsmul,add_comm]
  let a := (columnSplit I N (((shift y).toAdd ∘ e.symm) ∘ collapseCol)).1.2.1 i
  have he : β.symm a = 0 := hinj (hrow.symm.trans (hz.trans (map_zero inc).symm))
  exact congrArg Subtype.val he

#print axioms chosenTowerSingleLocalBad
end Q484.HeightGrid
