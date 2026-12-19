import Q484.MixedSlots.ThreeShiftMarkedCenterN7
import Q484.MixedSlots.ThreeShiftPoleEtaUniformN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair Classical

theorem threeShiftMarkedUniformN7 {B V W T : Type} [Fintype W] [Fintype B]
    {A : B ⊕ Fin 2 → Type} [∀ i, AddCommGroup (A i)]
    {E : V ⊕ W → B ⊕ Fin 2 → Type} [∀ v i, AddCommGroup (E v i)]
    (moving : ∀ i : B, Finset (A (.inl i))) (origin : ∀ i, 0 ∈ moving i)
    (place : ∀ v i, A i →+ E v i) (base : ∀ v i, E v i)
    (L : W → (B ⊕ Fin 2) → PeriodPair) (q : ∀ w : W, ∀ i, ℂ →+ E (.inr w) i)
    (Λ : W → (B ⊕ Fin 2) → ℤ × ℤ →+ ℂ)
    (disc : ∀ w i, DiscreteTopology (q w i).ker)
    (surj : ∀ w i, Function.Surjective (q w i))
    (exactness : ∀ w i z, q w i z = 0 ↔ z ∈ Set.range (Λ w i))
    (range_eq : ∀ w i, Set.range (Λ w i) = ((L w i).lattice : Set ℂ))
    (η : ∀ w i, (L w i).lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ w i, ∀ t ∉ (L w i).lattice, ∀ p : (L w i).lattice.toAddSubgroup,
      tracePeriodZeta (L w i) (t + p.val) = tracePeriodZeta (L w i) t + η w i p)
    (P : T) (markB markC : W → B → T → ℂ)
    (hm : ∀ w i, base (.inr w) (.inl i) = q w (.inl i) (markB w i P))
    (hf : ∀ w i, base (.inr w) (.inr i) = 0) :
    let D := threeShiftFixedPolesN7 (A:=A) moving
    let a := threeShiftPoleCenterN7 D place base
    let b : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markB w i P) (fun _ => 0)
    let c : W → (B ⊕ Fin 2) → ℂ := fun w => Sum.elim (fun i => markC w i P) (fun _ => 0)
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ M ∧
      (∀ w i, ∀ x ∈ (q w i).ker, ‖x‖ < δ → x = (0 : ℂ)) ∧
      ∀ N : ℕ, 0 < N →
      (∀ w i, ∀ x y z : E (.inr w) i,
        (∃ u : ℂ, q w i u = y-x ∧ ‖u‖ ≤ δ/(3*N)) →
        (∃ u : ℂ, q w i u = z-x ∧ ‖u‖ ≤ δ/(3*N)) →
        N • (y-z) = 0 → y = z) ∧
      ∀ (G : Type) [Fintype G] (w : W) (y : ∀ i, G → E (.inr w) i)
        (hit : ∀ l : threeShiftPoleLabelsN7 D, E (.inr w) l.1 → Prop),
      (∀ l t, hit l t ↔ ∃ u : ℂ, q w l.1 u = t - a (.inr w) l ∧ ‖u‖ ≤ δ / (3*N)) →
      ∀ g : G, g ∉ (Finset.univ.filter fun x => ∃ l, hit l (y l.1 x)) →
      ∀ i, ∀ z : ℂ, q w i z = y i g →
      ∀ v : (L w i).lattice.toAddSubgroup, v.val = N • z →
      ∀ j : Fin 3, ‖(![η w i v/N + c w i - tracePeriodZeta (L w i) (z+b w i),
        ℘[L w i] (z+b w i), ℘'[L w i] (z+b w i)] : Fin 3 → ℂ) j‖ ≤ M * (N : ℝ)^3 := by
  intro D a b c
  obtain ⟨δ,M,hd,h1,hM,gap,h⟩ := threeShiftPoleEtaUniformN7
    (E := fun w i => E (.inr w) i) L q Λ disc surj exactness range_eq η shift b c
  refine ⟨δ,M,hd,h1,hM,gap,?_⟩
  intro N hn
  refine ⟨(h N hn).1,?_⟩
  intro G inst w y hit hh g hg
  have center : ∀ i, ∃ l : ↥(D i), l.val = 0 ∧
      a (.inr w) ⟨i,l⟩ = -(q w i (b w i)) :=
    threeShiftMarkedCenterN7 (A := A) moving origin place base (.inr w) (q w) P
      (markB w) (hm w) (hf w)
  choose label hl using center
  have good : g ∉ (Finset.univ.filter fun x => ∃ i, hit ⟨i,label i⟩ (y i x)) := by
    intro bad
    obtain ⟨_,i,hi⟩ := Finset.mem_filter.mp bad
    exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,label i⟩,hi⟩)
  intro i
  exact (h N hn).2 G w (fun t => a (.inr w) ⟨t,label t⟩) y
    (fun t => hit ⟨t,label t⟩) (fun t => hh ⟨t,label t⟩) g good i (hl i).2

#print axioms threeShiftMarkedUniformN7
end Q484.MixedSlots
