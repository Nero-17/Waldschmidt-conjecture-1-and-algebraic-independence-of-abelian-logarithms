import Q484.MixedSlots.FirstPeriodVeluPost

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy

theorem firstPeriodVeluFamily {I : Type} {D G : I → Type}
    {T V U : I × Fin 4 → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (G i)]
    [∀ l, AddCommGroup (T l)] [∀ l, AddCommGroup (V l)] [∀ l, AddCommGroup (U l)]
    (H : ∀ l : I × Fin 4, AddSubgroup (D l.1)) [∀ l, Fintype (H l)]
    (ι : ∀ i, D i →+ G i) (inj : ∀ i, Function.Injective (ι i))
    (L : I × Fin 4 → PeriodPair) (exp : ∀ i, ℂ →+ G i)
    (sur : ∀ i, Function.Surjective (exp i))
    (wide : ∀ (l : I × Fin 4) z, exp l.1 z ∈ (H l).map (ι l.1) ↔ z ∈ (L l).lattice)
    (out : ∀ l, ℂ →+ T l) (sur' : ∀ l, Function.Surjective (out l))
    (ker' : ∀ l z, out l z = 0 ↔ z ∈ (L l).lattice)
    (j : ∀ l, V l →+ T l) (hj : ∀ l, Function.Injective (j l))
    (φ : ∀ l : I × Fin 4, D l.1 →+ V l)
    (compat : ∀ (l : I × Fin 4) x z, exp l.1 z = ι l.1 x → out l z = j l (φ l x))
    (order : ∀ l, Fintype.card (H l) = firstDenominator l.2 ^ 2)
    (post : ∀ l, T l ≃+ U l) (vc : ∀ l : I × Fin 4, G l.1 →+ U l)
    (uniform : ∀ l z, vc l (exp l.1 z) = post l (out l z)) :
    ∃ dual : ∀ l : I × Fin 4, U l →+ G l.1,
      (∀ l z, dual l (vc l z) = firstDenominator l.2 ^ 2 • z) ∧
      ∀ l y, vc l (dual l y) = firstDenominator l.2 ^ 2 • y := by
  choose dual h using fun l : I × Fin 4 =>
    firstPeriodVeluPost (H l) (ι l.1) (inj l.1) (L l) (exp l.1) (sur l.1)
      (wide l) (out l) (sur' l) (ker' l) (j l) (hj l) (φ l) (compat l) l.2
      (order l) (post l) (vc l) (uniform l)
  exact ⟨dual,fun l => (h l).1,fun l => (h l).2⟩

#print axioms firstPeriodVeluFamily

theorem firstPeriodVeluFamilyCompat {I : Type} {D G : I → Type}
    {T V U : I × Fin 4 → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (G i)]
    [∀ l, AddCommGroup (T l)] [∀ l, AddCommGroup (V l)] [∀ l, AddCommGroup (U l)]
    (H : ∀ l : I × Fin 4, AddSubgroup (D l.1)) [∀ l, Fintype (H l)]
    (ι : ∀ i, D i →+ G i) (inj : ∀ i, Function.Injective (ι i))
    (L : I × Fin 4 → PeriodPair) (exp : ∀ i, ℂ →+ G i)
    (sur : ∀ i, Function.Surjective (exp i))
    (wide : ∀ (l : I × Fin 4) z, exp l.1 z ∈ (H l).map (ι l.1) ↔ z ∈ (L l).lattice)
    (out : ∀ l, ℂ →+ T l) (sur' : ∀ l, Function.Surjective (out l))
    (ker' : ∀ l z, out l z = 0 ↔ z ∈ (L l).lattice)
    (j : ∀ l, V l →+ T l) (hj : ∀ l, Function.Injective (j l))
    (φ : ∀ l : I × Fin 4, D l.1 →+ V l)
    (compat : ∀ (l : I × Fin 4) x z, exp l.1 z = ι l.1 x → out l z = j l (φ l x))
    (order : ∀ l, Fintype.card (H l) = firstDenominator l.2 ^ 2)
    (post : ∀ l, T l ≃+ U l) (vc : ∀ l : I × Fin 4, G l.1 →+ U l)
    (uniform : ∀ l z, vc l (exp l.1 z) = post l (out l z)) :
    (∀ l x, post l (j l (φ l x)) = vc l (ι l.1 x)) ∧
    ∃ dual : ∀ l : I × Fin 4, U l →+ G l.1,
      (∀ l z, dual l (vc l z) = firstDenominator l.2 ^ 2 • z) ∧
      ∀ l y, vc l (dual l y) = firstDenominator l.2 ^ 2 • y := by
  refine ⟨?_,firstPeriodVeluFamily H ι inj L exp sur wide out sur' ker' j hj φ compat
    order post vc uniform⟩
  intro l x
  obtain ⟨z,hz⟩ := sur l.1 (ι l.1 x)
  rw [← hz,uniform,compat l x z hz]

#print axioms firstPeriodVeluFamilyCompat
end Q484.MixedSlots
