import JV10Column1802
open Finset Q484.Division Q484.Readout Q484.Criterion
open scoped Classical Fin.CommRing
namespace Q484.Main

theorem selectionCountAB {n N s c q finitePlaces archPlaces : ℕ} [NeZero N]
    (hcs : c ≤ s) (hplace : 0 < finitePlaces)
    (hcount : 3 * (((finitePlaces + archPlaces) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c) :
    1 < q ∧ 0 < c ∧
    ∀ j : Option (Fin n), Fintype.card (Option (Fin n) → Fin n → ZMod N) =
      N^n * Fintype.card ({i : Option (Fin n) // i ≠ j} → Fin n → ZMod N) := by
  have hgrid : 0 < Fintype.card (FullGrid (Fin n) N) := Fintype.card_pos
  have hchoose := Nat.choose_pos hcs
  have hp : 0 < ((finitePlaces + archPlaces) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c :=
    Nat.mul_pos (Nat.mul_pos (by omega) hgrid) hchoose
  have hpow : 1 < q^c := by omega
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hh : q^c ≤ 1^c := Nat.pow_le_pow_left h c
    rw [one_pow] at hh
    omega
  · by_contra! h
    rw [show c = 0 by omega,pow_zero] at hpow
    omega
  · intro j
    have ht := translatedColumnCard1802 j (0 : Fin n → ZMod N) univ
    have hcard : Fintype.card (Fin n → ZMod N) = N^n := by
      rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    simpa only [mem_univ,filter_true,card_univ,hcard] using ht
end Q484.Main
