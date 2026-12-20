import Q484.HeightFull.ChosenTowerBad
import Q484.HeightFull.OrbitDeleted
import Q484.Criterion.DiscBadCount
import Q484.JointCrystal.ManyNodeFrameDoublePhysical
import Q484.JointCrystal.ManyNodeFrameDouble
namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Q484.Scales Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Criterion Filter Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ Col I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]

theorem chosenTowerDoubleHalf :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (p : E →+ (I → B)) (mark : ∀ i, K i → B)
      (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N p z)),
    let ok := manyNodeDoubleRows P Q hQ basis β β e (manyNodeDoubleGood p mark)
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
      bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      (∀ y ∉ bad, ok y.toAdd) ∧
      ∀ y, ok y → ∀ i, p (orbitMarkedPoint Q basis (y ∘ e.symm)) i ≠ 0 := by
  filter_upwards [chosenDeleteBudget (2 * (Fintype.card (I ⊕ (Bool × Fin 2)) +
    2 * ∑ i, Fintype.card (K i)))] with m budget
  intro k hk nz N E B _ _ P Q hQ basis β p mark row ok
  let bad := univ.filter fun y => ¬ ok y
  have agree (y : Fin d → ZMod N) : ok y ↔
      Good (p (orbitMarkedPoint Q basis (y ∘ e.symm))) mark ∧
      ∀ s j, orbitPurePoint β (y ∘ e.symm) s j ≠ 0 := by
    let x := y ∘ e.symm
    have h : curveModelMarked N P ((curveModelDecode N P Q hQ basis β β x).1) =
        orbitMarkedPoint Q basis x :=
      curveModelMarked_coordinates P Q hQ (columnSplit I N x).1.1 (basis.symm (columnSplit I N x).1.2)
    unfold ok manyNodeDoubleRows manyNodeDoubleGood
    dsimp only
    rw [h]
    exact and_congr_right fun _ => ⟨fun ⟨hl,hr⟩ s => by cases s; exact hl; exact hr,
      fun hh => ⟨hh false,hh true⟩⟩
  have cov (y) (hy : y ∈ bad) :
      ∃ j, orbitShiftActual e Q basis β p (AddMonoidHom.id B) y j ∈ orbitDeleted mark j := by
    by_contra! h
    apply (mem_filter.mp hy).2
    apply (agree y).mpr
    apply (orbitDeleted_good mark _ _).mp
    intro j
    rcases j with i | ⟨s,j⟩
    · exact h (.inl i)
    · exact h (.inr (s,j))
  have hc : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card (Fin d → ZMod N) := by
    apply translatedBadCount (q:=(2 * ⌊smoothR m⌋₊^40)) ok (orbitShiftRow e) _ (Equiv.refl _)
    intro x
    obtain ⟨l,hl,cover⟩ := orbitShiftActual_loci e Q basis β β p (AddMonoidHom.id B)
      row (fun _ _ h => h) x bad (orbitDeleted mark) cov
    have rate : (∑ j, (l j).card) * (2 * ⌊smoothR m⌋₊^40) ≤ N^2 := by
      rw [← mul_assoc,mul_comm _ 2]
      exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2
        (hl.trans (orbitDeleted_card mark))).trans (Nat.le_add_right _ 4))).trans (budget k hk)
    have h := orbitShiftRate e bad x _ l rate
      (fun a => cover _ (by simp [orbitShiftRow]) (by simp [orbitShiftRow]))
    simpa only [bad,mem_filter,mem_univ,true_and] using h
  let t : (Fin d → ZMod N) ≃ Multiplicative (Fin d → ZMod N) := Multiplicative.ofAdd
  refine ⟨bad.map t.toEmbedding,?_,?_,fun y hy i => ((agree y).mp hy).1 i |>.1⟩
  · rw [card_map,← Fintype.card_congr t]
    exact hc
  · intro y hy
    by_contra hn
    exact hy (mem_map.mpr ⟨y.toAdd,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩)
#print axioms chosenTowerDoubleHalf
end Q484.Height

