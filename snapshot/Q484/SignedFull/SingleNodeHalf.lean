import Q484.HeightFull.Rank61SingleFibre
import Q484.HeightFull.ChosenTowerDoubleHalf
namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Q484.Scales Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Criterion Filter Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ SingleCol I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]

noncomputable def singleNodeRows {N : ℕ} [NeZero N] {E B T : Type}
    [AddCommGroup E] [AddCommGroup B] (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (f : ZMod N → E → (Fin 2 → B) → (Fin 2 → B) → T) (x : Fin d → ZMod N) : T :=
  let w := (x ∘ e.symm) ∘ collapseCol
  let y := curveModelDecode N P Q hQ basis β β w
  f (w .scalar) (curveModelMarked N P y.1) (fun j => (y.2.1 j).val) (fun j => (y.2.2 j).val)

theorem chosenTowerSingleHalf :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (p : E →+ (I → B)) (mark : ∀ i, K i → B)
      (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N p z)),
    let ok := singleNodeRows e P Q hQ basis β (manyNodeDoubleGood p mark)
    ∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
      bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      (∀ y ∉ bad, ok y.toAdd) ∧
      ∀ y, ok y → ∀ i, p (orbitMarkedPoint Q basis ((y ∘ e.symm) ∘ collapseCol)) i ≠ 0 := by
  let D := (Fintype.equivFin (Col I (PairIndex I))).symm
  filter_upwards [chosenTowerDoubleHalf (K:=K) D] with m half
  intro k hk nz N E B _ _ P Q hQ basis β p mark row ok
  obtain ⟨bad,hb,good,_⟩ := half k hk P Q hQ basis β p mark row
  let T := Fin 2 × Fin 2 → ZMod N
  let split := ((Equiv.arrowCongr e (Equiv.refl (ZMod N))).prodCongr (Equiv.refl T)).trans
    (Q484.HeightFull.rank61SplitCols.trans ((Equiv.arrowCongr D.symm (Equiv.refl (ZMod N))).trans
      Multiplicative.ofAdd))
  have cover (x : Fin d → ZMod N) (t : T) (hx : split (x,t) ∉ bad) : ok x := by
    have h := good _ hx
    have back : (split (x,t)).toAdd ∘ D.symm =
        Q484.HeightFull.rank61SplitCols (x ∘ e.symm,t) := by
      funext i
      change Q484.HeightFull.rank61SplitCols (x ∘ e.symm,t) (D (D.symm i)) = _
      rw [Equiv.apply_symm_apply]
    unfold manyNodeDoubleRows at h
    dsimp only at h
    rw [back] at h
    exact ⟨h.1,h.2.2,h.2.2⟩
  have hc := Q484.HeightFull.rank61SingleFibre split bad _ hb ok cover
  let u : (Fin d → ZMod N) ≃ Multiplicative (Fin d → ZMod N) := Multiplicative.ofAdd
  refine ⟨(univ.filter fun x => ¬ ok x).map u.toEmbedding,?_,?_,?_⟩
  · rw [card_map,← Fintype.card_congr u]
    exact hc
  · intro y hy
    by_contra hn
    exact hy (mem_map.mpr ⟨y.toAdd,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩)
  · intro y hy i
    let w := (y ∘ e.symm) ∘ collapseCol
    have h : curveModelMarked N P ((curveModelDecode N P Q hQ basis β β w).1) =
        orbitMarkedPoint Q basis w :=
      curveModelMarked_coordinates P Q hQ (columnSplit I N w).1.1 (basis.symm (columnSplit I N w).1.2)
    change p (orbitMarkedPoint Q basis w) i ≠ 0
    rw [← h]
    exact (hy.1 i).1

#print axioms chosenTowerSingleHalf
end Q484.Height
