import Q484.Crystal.ExceptionNeroSpecialN7FixedKernel23
import Q484.Crystal.ExceptionNeroFirstVeluCanonical

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine

theorem specialN7KernelCoordinates23 {K D U : Type} [Field K] [DecidableEq K]
    [AddCommGroup D] [AddCommGroup U] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (W : Fin 4 → WeierstrassCurve.Affine K) [∀ j, (W j).IsElliptic]
    (r₀ : E.Point →+ D) (sourceMark : D ≃+ U)
    (good : ∃ e : killedBy 4900 E.Point ≃+ killedBy 4900 D, ∀ x, (e x).val = r₀ x.val)
    (β : Fin 4 → U →+ U) (order : ∀ j, Nat.card (β j).ker = firstDenominator j ^ 2)
    (H : Fin 4 → AddSubgroup E.Point) [ft : ∀ j, Fintype (H j)]
    [de : ∀ j, DecidableEq (H j)]
    (fixed : ∀ j x, x ∈ H j ↔ 4900 • x = 0 ∧ β j (sourceMark (r₀ x)) = 0)
    (q : ∀ j, E.Point →+ (W j).Point) (ker : ∀ j, (q j).ker = H j)
    (coords : ∀ j x, x ∉ H j →
      affineCoords (W j) (q j x) false =
        (∑ h : H j, affineCoords E (x+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0 : H j), affineCoords E h.val false ∧
      affineCoords (W j) (q j x) true = ∑ h : H j, affineCoords E (x+h.val) true) :
    (∀ j x, x ∈ (q j).ker ↔ 4900 • x = 0 ∧ β j (sourceMark (r₀ x)) = 0) ∧
    (∀ j [Fintype (q j).ker] [DecidableEq (q j).ker], ∀ x, x ∉ (q j).ker →
      affineCoords (W j) (q j x) false =
        (∑ h : (q j).ker, affineCoords E (x+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0 : (q j).ker), affineCoords E h.val false ∧
      affineCoords (W j) (q j x) true = ∑ h : (q j).ker, affineCoords E (x+h.val) true) := by
  obtain ⟨L,hL⟩ := specialN7FixedKernel23 r₀ sourceMark good β order
  have same (j : Fin 4) : H j = L j := by
    ext x
    exact (fixed j x).trans ((hL j).1 x).symm
  constructor
  · intro j
    exact (hL j).2.2 _ (q j) ((ker j).trans (same j))
  · intro j
    rw [ker j]
    intro f d
    have hf : f = ft j := Subsingleton.elim _ _
    have hd : d = de j := Subsingleton.elim _ _
    subst f
    subst d
    exact coords j

#print axioms specialN7KernelCoordinates23
end Q484.Crystal.NeroFirstCopy
