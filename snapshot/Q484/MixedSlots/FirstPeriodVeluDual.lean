import Q484.MixedSlots.FirstPeriodVelu
import Q484.MixedSlots.FirstPeriodKernelMarked

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy

theorem firstPeriodDualOfSurj {G T : Type*} [AddCommGroup G] [AddCommGroup T]
    (q : G →+ T) (sur : Function.Surjective q) (n : ℕ)
    (kill : ∀ x, q x = 0 → n • x = 0) :
    ∃ dual : T →+ G, (∀ x, dual (q x) = n • x) ∧ ∀ y, q (dual y) = n • y := by
  choose f hf using sur
  have same (x y : G) (h : q x = q y) : n • x = n • y := by
    have hz := kill (x-y) (by rw [map_sub,h,sub_self])
    rw [smul_sub] at hz
    exact sub_eq_zero.mp hz
  let d : T →+ G := {
    toFun := fun y => n • f y
    map_zero' := (same (f 0) 0 (by rw [hf,map_zero])).trans (smul_zero n)
    map_add' := fun x y => (same (f (x+y)) (f x + f y)
      (by rw [hf,map_add,hf,hf])).trans (smul_add n _ _) }
  refine ⟨d,fun x => same (f (q x)) x (hf (q x)),?_⟩
  intro y
  change q (n • f y) = n • y
  rw [map_nsmul,hf]

theorem firstPeriodVeluDual {G T : Type*} [AddCommGroup G] [AddCommGroup T]
    (a : Fin 4) (q : G →+ T) (sur : Function.Surjective q)
    (degree : Nat.card q.ker = firstDenominator a ^ 2) :
    ∃ dual : T →+ G, (∀ x, dual (q x) = firstDenominator a ^ 2 • x) ∧
      ∀ y, q (dual y) = firstDenominator a ^ 2 • y := by
  apply firstPeriodDualOfSurj q sur
  intro x hx
  rw [← degree]
  have h : Nat.card q.ker • (⟨x,hx⟩ : q.ker) = 0 := card_nsmul_eq_zero'
  exact congrArg (fun z : q.ker => z.val) h

theorem firstPeriodVeluDualActual {D G T V : Type*} [AddCommGroup D] [AddCommGroup G]
    [AddCommGroup T] [AddCommGroup V] (H : AddSubgroup D) [Fintype H]
    (ι : D →+ G) (inj : Function.Injective ι)
    (L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (exp' : ℂ →+ T) (sur' : Function.Surjective exp')
    (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (j : V →+ T) (hj : Function.Injective j) (φ : D →+ V)
    (compat : ∀ x z, exp z = ι x → exp' z = j (φ x))
    (a : Fin 4) (order : Fintype.card H = firstDenominator a ^ 2) :
    ∃ q : G →+ T, Function.Surjective q ∧ (∀ z, q (exp z) = exp' z) ∧
      q.comp ι = j.comp φ ∧ q.ker = H.map ι ∧ φ.ker = H ∧
      ∃ dual : T →+ G, (∀ x, dual (q x) = firstDenominator a ^ 2 • x) ∧
        ∀ y, q (dual y) = firstDenominator a ^ 2 • y := by
  obtain ⟨q,hs,hq,comm,hk,hφ,card,_⟩ :=
    firstPeriodVelu H ι inj L' exp sur wide exp' sur' ker' j hj φ compat
  exact ⟨q,hs,hq,comm,hk,hφ,firstPeriodVeluDual a q hs (card.trans order)⟩

#print axioms firstPeriodVeluDualActual
#print axioms firstPeriodDualOfSurj
#print axioms firstPeriodVeluDual
end Q484.MixedSlots
