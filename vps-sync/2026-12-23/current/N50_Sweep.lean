import N50_Chambers
import N50DirectionWallsAE
import N50SuppliedNeighbor
namespace Q484.Spectral
open MeasureTheory Q484.Tensor
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private theorem n50_sign {L : Type} [Fintype L] (s : L → Bool) :
    (∏ l, if s l then (-1 : ℂ) else 1) = 1 ∨
    (∏ l, if s l then (-1 : ℂ) else 1) = -1 := by
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    rcases ih with h|h <;> rw [h] <;> cases hs : s i <;> simp

theorem n50_signed {r R : ℕ} {J : Type} [Fintype J] {g : Fin r → ℝ}
    (P : J → FixedPorts r R) (c : PortChoice P g) {L : Type} [Fintype L]
    (sign : latticeInputs (chamberPorts P c) → latticeWords (chamberPorts P c) → L → Bool) :
    let D := chamberPorts P c
    let coeff := sweepCoefficient (latticeValid D) (latticeOutput D) sign
    let e := latticeSupportEquiv D sign
    (∀ u, ∃! w, latticeValid D u w) ∧
    (∀ u v, coeff u v = 0 ∨ coeff u v = 1 ∨ coeff u v = -1) ∧
    (∀ u, (e.symm u).val.1 = u) ∧ (∀ p, e.symm p.val.1 = p) := by
  intro D coeff e
  refine ⟨latticeWords_unique D, ?_, fun u => e.apply_symm_apply u,
    fun p => e.symm_apply_apply p⟩
  intro u v
  obtain ⟨w,hw,_⟩ := latticeWords_unique D u
  unfold coeff
  rw [sweepCoefficient_eq _ _ _ (latticeWords_unique D) u w hw v]
  split
  · exact Or.inr (n50_sign (sign u w))
  · exact Or.inl rfl

theorem n50_sweep {r : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    (sites : J → Finset (Fin r)) (same : ∀ R j, (P R j).sites = sites j)
    (hne : ∀ j, (sites j).Nonempty) (x : Fin r → ℝ × ℝ) (hx : Function.Injective x) :
    ∀ᵐ d ∂directionMeasure, ∃ star : J → Fin r,
      ∀ g : Fin r → ℝ, (∀ i j, direction d (x i) < direction d (x j) ↔ g i < g j) →
      ∀ R, ∃ c : PortChoice (P R) g, c.star = star ∧
      (∀ j (k : Fin (R^3)) i, i ∈ sites j → i ≠ star j →
        ∀ o p : Fin r → Fin R, checkAt i o = checkAt (star j) p →
        latticePoint g 0 (fun t => (p t).val) < latticePoint g 0 (fun t => (o t).val) ∧
        (j,k,p) ≠ (j,k,o)) ∧
      (∀ F : PortSymbols (P R), ∀ w : latticeWords (chamberPorts (P R) c),
        portsCopy (P R) (liftWord (P R) c F w)) ∧
      ∀ (L : Type) [Fintype L]
        (sign : latticeInputs (chamberPorts (P R) c) →
          latticeWords (chamberPorts (P R) c) → L → Bool),
        let D := chamberPorts (P R) c
        let coeff := sweepCoefficient (latticeValid D) (latticeOutput D) sign
        let e := latticeSupportEquiv D sign
        (∀ u, ∃! w, latticeValid D u w) ∧
        (∀ u v, coeff u v = 0 ∨ coeff u v = 1 ∨ coeff u v = -1) ∧
        (∀ u, (e.symm u).val.1 = u) ∧ (∀ p, e.symm p.val.1 = p) := by
  filter_upwards [n50_directionWalls_ae x hx] with d hd
  obtain ⟨star,hstar⟩ := n50_chambers P sites same hne _ hd.2
  refine ⟨star,?_⟩
  intro g order R
  obtain ⟨c,hc,_,_⟩ := hstar g order R
  refine ⟨c,hc,?_,liftWord_copy (P R) c,fun L _ sign => n50_signed (P R) c sign⟩
  intro j k i hi hn o p he
  rw [← hc] at hn he
  exact n50_supplied_neighbor c j k i (by rw [same]; exact hi) hn o p he 0

#print axioms n50_sweep
end Q484.Spectral
