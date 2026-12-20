import Q484.HeightFull.RankArchShift
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection
noncomputable section
open scoped Classical
variable {I B G H : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup G]
    [AddCommGroup H] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)

def rankArchTorusRow (π : G →+ H) (disk : AddSubgroup H) :
    G →+ H ⧸ disk := (QuotientAddGroup.mk' disk).comp π

theorem rankArchTorusRow_zero (π : G →+ H) (disk : AddSubgroup H) (g : G) :
    rankArchTorusRow π disk g = 0 ↔ π g ∈ disk :=
  QuotientAddGroup.eq_zero_iff _

variable (row : I → G →+ H) (ι : B →+ H)
    (ht : ∀ (a : TorsionCoords I N) (i : I),
      row i (basis.symm a).val = ι (β.symm (a.1 i)).val)

include ht in
theorem rankArchTorusRow_avoid
    (hinj : Function.Injective (fun z : killedBy N B => ι z.val)) (hN : 4 < N * N)
    (j : PairIndex I) (S : Finset G) (hs : S.card ≤ 4) :
    ∃ a, ∀ b ∈ S, row j.val.1 (a+b) ≠ 0 := by
  let emb : ZMod N × ZMod N → H := fun z => ι (β.symm z).val
  have hi : Function.Injective emb := hinj.comp β.symm.injective
  have hc : (S.image (fun b => -row j.val.1 b)).card <
      (Finset.univ.image emb).card := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_prod,
      ZMod.card]
    exact lt_of_le_of_lt (Finset.card_image_le.trans hs) hN
  obtain ⟨w,hw,hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(basis.symm (fun _ => z,0)).val,?_⟩
  intro b hb he
  rw [map_add,ht] at he
  exact hw' (Finset.mem_image.mpr ⟨b,hb,(eq_neg_of_add_eq_zero_left he).symm⟩)

include ht in
theorem rankArchTorusRow_shift (Q : G) (r : Row)
    (hq : ∀ i, row i Q = ι (β.symm (r i)).val)
    (c : Cent) (f : Row → Cent) (y : Multiplicative (Fin d → ZMod N)) (i : I) :
    let shift := rankArchShift e r c (fun _ a _ => f a)
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let u := (columnSplit I N ((shift y).toAdd ∘ e.symm)).1
    row i (t.1.val • Q + (basis.symm t.2).val) = ι (β.symm (u.2.1 i)).val := by
  dsimp only
  rw [rankArchShift_split, map_add, map_nsmul, hq, ht]
  let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
  change t.1.val • ι (β.symm (r i)).val + ι (β.symm (t.2.1 i)).val =
    ι (β.symm (t.2.1 i + t.1 • r i)).val
  have h : t.1 • r i = t.1.val • r i := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
  rw [h,map_add,map_nsmul,AddSubgroup.coe_add,AddSubgroup.coe_nsmul,map_add,map_nsmul,add_comm]

theorem rankArchTorusRow_inj (disk : AddSubgroup B)
    (free : ∀ b ∈ disk, N • b = (0 : B) → b = 0) :
    Function.Injective (fun z : killedBy N B => QuotientAddGroup.mk' disk z.val) := by
  intro a b h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply free
  · apply (QuotientAddGroup.eq_zero_iff (N := disk) _).mp
    change QuotientAddGroup.mk' disk (a.val - b.val) = 0
    rw [map_sub,sub_eq_zero]
    exact h
  · exact (a - b).property

include ht in
theorem rankArchTorusRow_orbit (Q : G) (r : Row)
    (hq : ∀ i, row i Q = ι (β.symm (r i)).val)
    (c : Cent) (f : Row → Cent) (y : Multiplicative (Fin d → ZMod N)) (i : I) :
    let shift := rankArchShift e r c (fun _ a _ => f a)
    row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      ι (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i)) :=
  rankArchTorusRow_shift e β basis row ι ht Q r hq c f y i

theorem rankArchTorusRow_division (π : I → G →+ B) (disk : AddSubgroup B)
    (R Q : G) (hQ : N • Q = R)
    (div : ∀ i, ∃ a ∈ disk, N • a = π i R) :
    ∃ r : Row, ∀ i, rankArchTorusRow (π i) disk Q =
      QuotientAddGroup.mk' disk (β.symm (r i)).val := by
  choose a ha he using div
  have kill (i : I) : N • (π i Q - a i) = 0 := by
    rw [smul_sub,← map_nsmul,hQ,he,sub_self]
  refine ⟨fun i => β ⟨π i Q - a i,kill i⟩,?_⟩
  intro i
  rw [β.symm_apply_apply]
  change QuotientAddGroup.mk' disk (π i Q) = QuotientAddGroup.mk' disk (π i Q - a i)
  have hz : QuotientAddGroup.mk' disk (a i) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (ha i)
  rw [map_sub,hz,sub_zero]

#print axioms rankArchTorusRow_division
#print axioms rankArchTorusRow_orbit
#print axioms rankArchTorusRow_inj
#print axioms rankArchTorusRow_shift
#print axioms rankArchTorusRow_avoid
end
end Q484.HeightGrid
