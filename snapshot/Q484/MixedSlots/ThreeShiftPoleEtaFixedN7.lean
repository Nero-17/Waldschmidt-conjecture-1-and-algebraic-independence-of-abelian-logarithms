import Q484.MixedSlots.ThreeShiftPoleEtaFamilyN7
import Q484.MixedSlots.ThreeShiftFixedDenN7

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy
open Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair Classical
attribute [local instance] jetAdditive

theorem threeShiftPoleEtaFixedN7 {m k d : ℕ} [NeZero (m^k)]
    {B V W T : Type} [Fintype B]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (moving : ∀ i : B, Finset (WeierstrassCurve.Affine.Point ((curve (.inl i)).baseChange Ω)))
    (slot : (B ⊕ Fin 2) → Fin 2 ↪ Fin d)
    {E : V ⊕ W → (B ⊕ Fin 2) → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (base : ∀ v i, E v i)
    (q : ∀ w : W, ∀ i, ℂ →+ E (.inr w) i) (w : W)
    (L : (B ⊕ Fin 2) → PeriodPair) (Λ : (B ⊕ Fin 2) → ℤ × ℤ →+ ℂ)
    (surj : ∀ i, Function.Surjective (q w i))
    (exactness : ∀ i z, q w i z = 0 ↔ z ∈ Set.range (Λ i))
    (range_eq : ∀ i, Set.range (Λ i) = ((L i).lattice : Set ℂ))
    (η : ∀ i, (L i).lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ i, ∀ t ∉ (L i).lattice, ∀ p : (L i).lattice.toAddSubgroup,
      tracePeriodZeta (L i) (t + p.val) = tracePeriodZeta (L i) t + η i p)
    (P : T) (markB markC : B → T → ℂ) :
    let D := threeShiftFixedPolesN7 (A:=fun i => WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)) moving
    let I := threeShiftPoleLabelsN7 D
    let a := threeShiftPoleCenterN7 D place base
    let b : B ⊕ Fin 2 → ℂ := Sum.elim (fun i => markB i P) (fun _ => 0)
    let c : B ⊕ Fin 2 → ℂ := Sum.elim (fun i => markC i P) (fun _ => 0)
    ∀ δ : W → I → ℝ, (∀ w l, 0 < δ w l) →
      ∃ M : ℝ, 1 ≤ M ∧
      ∀ hit : ∀ v, ∀ l : I, E v l.1 → Prop,
      (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l.1 u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ w l / (3 * (m^k : ℕ))) →
      let read := fun (l : I) (g : Multiplicative (Fin d → ZMod (m^k))) =>
        threeShiftBettiReadN7 β place (m^k) (.inr w) l.1 (threeShiftSlotProjN7 slot l.1 g)
      ∀ g : Multiplicative (Fin d → ZMod (m^k)),
      g ∉ (Finset.univ.filter fun x => ∃ l, hit (.inr w) l (read l x)) →
      ∀ l : I, a (.inr w) l = -(q w l.1 (b l.1)) →
      ∀ z : ℂ, q w l.1 z = read l g →
      ∀ v : (L l.1).lattice.toAddSubgroup, v.val = (m^k : ℕ) • z →
      ∀ j : Fin 3, ‖(![η l.1 v/(m^k : ℕ) + c l.1 - tracePeriodZeta (L l.1) (z+b l.1),
        ℘[L l.1] (z+b l.1), ℘'[L l.1] (z+b l.1)] : Fin 3 → ℂ) j‖ ≤
        M * (((m^k : ℕ) : ℝ)^3) := by
  intro D I a b c δ hd
  obtain ⟨M,hM,price⟩ := threeShiftPoleEtaFamilyN7
    (I := I) (G := Multiplicative (Fin d → ZMod (m^k))) (E := fun l : I => E (.inr w) l.1)
    (fun l => L l.1) (fun l => q w l.1) (fun l => Λ l.1) (fun l => surj l.1)
    (fun l => exactness l.1) (fun l => range_eq l.1) (fun l => η l.1) (fun l => shift l.1)
    (fun l => b l.1) (fun l => c l.1) (δ w) (hd w)
  refine ⟨M,hM,?_⟩
  intro hit hh read
  exact price (m^k) (Nat.pos_of_ne_zero (NeZero.ne (m^k))) (a (.inr w)) read
    (hit (.inr w)) (hh w)

#print axioms threeShiftPoleEtaFixedN7
end Q484.MixedSlots
