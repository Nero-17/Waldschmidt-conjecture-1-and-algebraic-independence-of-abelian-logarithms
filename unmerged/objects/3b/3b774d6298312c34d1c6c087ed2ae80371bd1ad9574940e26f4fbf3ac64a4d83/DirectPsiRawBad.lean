import Q484.HeightFull.OrbitShiftPosition

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Height Finset
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))

include row in
theorem psiRawBad {L W : Type} (ht : Function.Injective t)
    (recv : Finset L) (c q : ℕ) (bad : L → Finset Rows) (arch : W → Finset Rows)
    (D : L → Rows → J → Finset B) (D' : W → Rows → J → Finset B)
    (ha : ∀ w x, (∑ j, (D' w x j).card)*q ≤ N^2)
    (hb : ∀ l ∈ recv, ∀ x, (∑ j, (D l x j).card)*q ≤ N^2)
    (hc : ∀ l ∉ recv, ∀ x, (∑ j, (D l x j).card) ≤ c)
    (hf : ∀ l x (y : Rows), y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftActual e Q basis β p t (x+y) j ∈ D l x j)
    (hw : ∀ w x (y : Rows), y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ arch w → ∃ j, orbitShiftActual e Q basis β p t (x+y) j ∈ D' w x j) :
    (∀ w x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ arch w).card * q ≤
      Fintype.card (J → A)) ∧
    (∀ w ∈ recv, ∀ x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad w).card * q ≤
      Fintype.card (J → A)) ∧
    ∃ loci : L → Rows → J → Finset A,
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) := by
  have localize (x : Rows) (s : Finset Rows) (points : J → Finset B)
      (cover : ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ s → ∃ j, orbitShiftActual e Q basis β p t (x+y) j ∈ points j) :
      ∃ loci : J → Finset A, (∑ j, (loci j).card) ≤ ∑ j, (points j).card ∧
        ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
          x+y ∈ s → ∃ j, orbitShiftPair e j (x+y) ∈ loci j := by
    refine orbitShiftForbidden e s x (orbitShiftPosition e Q β b p t x)
      (orbitShiftPosition_inj e Q β b p t ht x) points ?_
    intro y hy hz hs
    obtain ⟨j,hj⟩ := cover y hy hz hs
    exact ⟨j,by rw [orbitShiftPosition_eq e Q basis β b p t row x y hy]; exact hj⟩
  choose loci hl ho using fun l x => localize x (bad l) (D l x) (hf l x)
  refine ⟨?_,?_,loci,fun l h x => (hl l x).trans (hc l h x),fun l _ => ho l⟩
  · intro w x
    obtain ⟨s,hs,hs'⟩ := localize x (arch w) (D' w x) (hw w x)
    exact orbitShiftRate e _ x q s ((Nat.mul_le_mul_right q hs).trans (ha w x))
      (fun a => hs' _ (by simp [orbitShiftRow]) (by simp [orbitShiftRow]))
  · intro l h x
    exact orbitShiftRate e _ x q (loci l x) ((Nat.mul_le_mul_right q (hl l x)).trans (hb l h x))
      (fun a => ho l x _ (by simp [orbitShiftRow]) (by simp [orbitShiftRow]))

#print axioms psiRawBad
end Q484.Signed.Direct
