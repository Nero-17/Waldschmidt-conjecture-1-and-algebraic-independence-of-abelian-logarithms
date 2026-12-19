import Q484.MixedSlots.FirstPeriodVeluDual

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy

theorem firstPeriodVeluKill {D G T V : Type*} [AddCommGroup D] [AddCommGroup G]
    [AddCommGroup T] [AddCommGroup V] (a : Fin 4)
    (ι : D →+ G) (inj : Function.Injective ι) (j : V →+ T)
    (φ : D →+ V) (q : G →+ T) (dual : T →+ G)
    (compat : ∀ x, j (φ x) = q (ι x))
    (comp : ∀ x, dual (q x) = firstDenominator a ^ 2 • x) :
    ∀ x, φ x = 0 → firstDenominator a ^ 2 • x = 0 := by
  intro x hx
  apply inj
  rw [map_nsmul,← comp,← compat,hx,map_zero,map_zero,map_zero]

theorem firstPeriodVeluKillOfDegree {D G T V : Type*} [AddCommGroup D] [AddCommGroup G]
    [AddCommGroup T] [AddCommGroup V] (a : Fin 4)
    (ι : D →+ G) (inj : Function.Injective ι) (j : V →+ T)
    (φ : D →+ V) (q : G →+ T) (sur : Function.Surjective q)
    (compat : q.comp ι = j.comp φ)
    (degree : Nat.card q.ker = firstDenominator a ^ 2) :
    ∀ x, φ x = 0 → firstDenominator a ^ 2 • x = 0 := by
  obtain ⟨dual,comp,_⟩ := firstPeriodVeluDual a q sur degree
  exact firstPeriodVeluKill a ι inj j φ q dual
    (fun x => congrArg (fun f : D →+ T => f x) compat.symm) comp

#print axioms firstPeriodVeluKill
#print axioms firstPeriodVeluKillOfDegree
end Q484.MixedSlots
