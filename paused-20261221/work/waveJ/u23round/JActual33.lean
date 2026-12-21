import Q484.SignedFull.FamilyTheorem
namespace Q484.Signed
open Q484.Crystal Module

variable {I F L : Type} {ι : I → Type} [Field F] [Field L] [CharZero L] [Algebra F L]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {T : Matrix (Fin 2) (Fin 2) L} {q : ∀ i, ι i → L} {H : ∀ i, Sym2 (ι i) → L}

theorem FamilyConclusions.completeConnected (family : FamilyConclusions (F := F) T q H)
    (Ti : I → Matrix (Fin 2) (Fin 2) L) (root : I) (rel : I → I → Prop)
    (hroot : T = Ti root)
    (edge : ∀ {i j}, rel i j → matrixField F (Ti i) = matrixField F (Ti j))
    (connected : ∀ i, Relation.ReflTransGen rel root i)
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : I → ℤ) (ha : ∀ i, (p : ℤ) ∣ a i) :
    CMFamilyTheorem F T Ti q H p a := by
  refine family.complete Ti ?_ hp a ha
  intro i
  have path := connected i
  induction path with
  | refl => rw [hroot]
  | tail _ e ih => exact ih.trans (edge e)
end Q484.Signed
