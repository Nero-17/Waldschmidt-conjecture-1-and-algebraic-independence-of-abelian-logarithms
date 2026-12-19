import Q484.MixedSlots.ThreeShiftPoleEtaFixedN7
import Q484.MixedSlots.ThreeShiftComplexSepN7

namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair Classical

theorem threeShiftPoleEtaUniformN7 {W I : Type} [Fintype W] [Fintype I]
    {E : W → I → Type} [∀ w i, AddCommGroup (E w i)]
    (L : W → I → PeriodPair) (q : ∀ w i, ℂ →+ E w i)
    (Λ : W → I → ℤ × ℤ →+ ℂ)
    (disc : ∀ w i, DiscreteTopology (q w i).ker)
    (surj : ∀ w i, Function.Surjective (q w i))
    (exactness : ∀ w i z, q w i z = 0 ↔ z ∈ Set.range (Λ w i))
    (range_eq : ∀ w i, Set.range (Λ w i) = ((L w i).lattice : Set ℂ))
    (η : ∀ w i, (L w i).lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ w i, ∀ t ∉ (L w i).lattice, ∀ p : (L w i).lattice.toAddSubgroup,
      tracePeriodZeta (L w i) (t + p.val) = tracePeriodZeta (L w i) t + η w i p)
    (b c : W → I → ℂ) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ M ∧
      (∀ w i, ∀ x ∈ (q w i).ker, ‖x‖ < δ → x = (0 : ℂ)) ∧
      ∀ N : ℕ, 0 < N →
      (∀ w i, ∀ a y z : E w i,
        (∃ u : ℂ, q w i u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
        (∃ u : ℂ, q w i u = z-a ∧ ‖u‖ ≤ δ/(3*N)) →
        N • (y-z) = 0 → y = z) ∧
      ∀ (G : Type) [Fintype G] (w : W) (a : ∀ i, E w i)
        (y : ∀ i, G → E w i) (hit : ∀ i, E w i → Prop),
      (∀ i t, hit i t ↔ ∃ u : ℂ, q w i u = t - a i ∧ ‖u‖ ≤ δ / (3*N)) →
      ∀ g : G, g ∉ (Finset.univ.filter fun x => ∃ i, hit i (y i x)) →
      ∀ i, a i = -(q w i (b w i)) →
      ∀ z : ℂ, q w i z = y i g → ∀ v : (L w i).lattice.toAddSubgroup, v.val = N • z →
      ∀ j : Fin 3, ‖(![η w i v/N + c w i - tracePeriodZeta (L w i) (z+b w i),
        ℘[L w i] (z+b w i), ℘'[L w i] (z+b w i)] : Fin 3 → ℂ) j‖ ≤ M * (N : ℝ)^3 := by
  choose d hd gap using fun w i => @threeShiftComplexGapN7 (q w i).ker (disc w i)
  have lower (s : Finset (W × I)) :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ s, δ ≤ d p.1 p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
    | @insert p s _ ih =>
      obtain ⟨δ,hδ,h1,h⟩ := ih
      refine ⟨min δ (d p.1 p.2),lt_min hδ (hd _ _),(min_le_left _ _).trans h1,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h t ht)
  obtain ⟨δ,hδ,h1,small⟩ := lower Finset.univ
  have sep (w : W) (i : I) (x : ℂ) (hx : x ∈ (q w i).ker) (h : ‖x‖ < δ) : x = 0 :=
    gap w i x hx (h.trans_le (small (w,i) (Finset.mem_univ _)))
  choose C hc bound using fun w i => threeShiftEtaMarkedAllN7 (L w i) (q w i)
    (Λ w i) (surj w i) (exactness w i) (range_eq w i) (η w i) (shift w i) (b w i) (c w i)
  obtain ⟨M,hM,price⟩ := threeGridMarkedPriceN7 (fun _ : W × I => δ) (fun _ => hδ)
    (fun p N (z : ℂ) => ‖z‖ ≤ C p.1 p.2 / (δ / (3*N))^3)
    (fun _ _ z => z) (fun p => ⟨C p.1 p.2,hc p.1 p.2,fun _ _ _ hz => hz⟩)
  refine ⟨δ,M,hδ,h1,hM,sep,?_⟩
  intro N hn
  refine ⟨fun w i a y z => threeShiftComplexSepN7 (q w i) hδ (sep w i) hn
    (a := a) (y := y) (z := z),?_⟩
  intro G inst w a y hit hh g hg i ha z hz v hv j
  apply price (w,i) N hn
  refine bound w i N hn δ hδ h1 z ?_ v hv j
  rw [hz, ← ha]
  exact fun inside => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,(hh i _).mpr inside⟩)

#print axioms threeShiftPoleEtaUniformN7
end Q484.MixedSlots
