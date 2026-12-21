import JV10Project1720
open Finset Q484.Division Q484.Readout Q484.Criterion
open scoped Classical Fin.CommRing
namespace Q484.Main

theorem translatedColumnCard1802 {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq I] [DecidableEq G]
    (j : I) (offset : G) (bad : Finset G) :
    (univ.filter fun a : I → G => offset + a j ∈ bad).card =
      bad.card * Fintype.card ({i : I // i ≠ j} → G) := by
  classical
  rw [← Finset.card_univ (α := {i : I // i ≠ j} → G), ← Finset.card_product]
  refine Finset.card_bij (fun a _ => (offset + a j, fun i : {i : I // i ≠ j} => a i.val))
    ?_ ?_ ?_
  · intro a ha
    exact mem_product.mpr ⟨(mem_filter.mp ha).2,mem_univ _⟩
  · intro a _ b _ h
    funext i
    by_cases hi : i = j
    · subst i
      exact add_left_cancel (congrArg Prod.fst h)
    · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
  · rintro ⟨y,z⟩ hy
    let a := fun i : I => if h : i = j then y - offset else z ⟨i,h⟩
    have he : offset + a j = y := by simp [a]
    refine ⟨a,mem_filter.mpr ⟨mem_univ _,he.symm ▸ (mem_product.mp hy).1⟩,?_⟩
    apply Prod.ext
    · exact he
    · funext i
      exact dif_neg i.property

theorem projectedColumnUnion1802 {n N : ℕ} [NeZero N]
    (b : Fin n → ZMod N) (x : FullGrid (Fin n) N)
    (bad : Finset (Fin n → ZMod N)) :
    (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ∃ j : Option (Fin n), j.elim (x.2.1 + x.1.val • b) x.2.2 + a j ∈ bad).card ≤
    ∑ j : Option (Fin n), bad.card *
      Fintype.card ({i : Option (Fin n) // i ≠ j} → Fin n → ZMod N) := by
  classical
  let loss := fun j : Option (Fin n) =>
    univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      j.elim (x.2.1 + x.1.val • b) x.2.2 + a j ∈ bad
  refine le_trans (Finset.card_le_card (t := univ.biUnion loss) ?_) ?_
  · intro a ha
    obtain ⟨j,hj⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  · refine (Finset.card_biUnion_le).trans ?_
    exact le_of_eq (Finset.sum_congr rfl fun j _ =>
      translatedColumnCard1802 j (j.elim (x.2.1 + x.1.val • b) x.2.2) bad)
end Q484.Main
