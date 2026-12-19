import Q484.MixedSlots.ThreeShiftPoleEtaN7
import Q484.MixedSlots.ThreeGridMarkedPriceN7
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical
open scoped PeriodPair Classical

theorem threeShiftPoleEtaFamilyN7 {I G : Type} [Fintype I] [Fintype G]
    {E : I → Type} [∀ i, AddCommGroup (E i)]
    (L : I → PeriodPair) (q : ∀ i, ℂ →+ E i) (Λ : I → ℤ × ℤ →+ ℂ)
    (surj : ∀ i, Function.Surjective (q i))
    (exactness : ∀ i z, q i z = 0 ↔ z ∈ Set.range (Λ i))
    (range_eq : ∀ i, Set.range (Λ i) = ((L i).lattice : Set ℂ))
    (η : ∀ i, (L i).lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ i, ∀ t ∉ (L i).lattice, ∀ p : (L i).lattice.toAddSubgroup,
      tracePeriodZeta (L i) (t + p.val) = tracePeriodZeta (L i) t + η i p)
    (b c : I → ℂ) (δ : I → ℝ) (hd : ∀ i, 0 < δ i) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ, 0 < N →
      ∀ (a : ∀ l, E l) (y : ∀ l, G → E l) (hit : ∀ l, E l → Prop),
      (∀ l t, hit l t ↔ ∃ u : ℂ, q l u = t - a l ∧ ‖u‖ ≤ δ l / (3*N)) →
      ∀ g : G, g ∉ (Finset.univ.filter fun x => ∃ l, hit l (y l x)) →
      ∀ i, a i = -(q i (b i)) →
      ∀ w : ℂ, q i w = y i g → ∀ v : (L i).lattice.toAddSubgroup, v.val = N • w →
      ∀ j : Fin 3, ‖(![η i v/N + c i - tracePeriodZeta (L i) (w+b i),
        ℘[L i] (w+b i), ℘'[L i] (w+b i)] : Fin 3 → ℂ) j‖ ≤ M * (N : ℝ)^3 := by
  choose C hc bound using fun i => threeShiftPoleEtaN7 (G := G) (E := E)
    i (L i) (q i) (Λ i) (surj i) (exactness i) (range_eq i) (η i) (shift i) (b i) (c i)
  obtain ⟨M,hM,price⟩ := threeGridMarkedPriceN7 (fun i => min (δ i) 1)
    (fun i => lt_min (hd i) zero_lt_one)
    (fun i N (z : ℂ) => ‖z‖ ≤ C i / (min (δ i) 1 / (3*N))^3)
    (fun _ _ z => z) (fun i => ⟨C i,hc i,fun _ _ _ hz => hz⟩)
  refine ⟨M,hM,?_⟩
  intro N hn a y hit hh g hg i ha w hw v hv j
  refine price i N hn _ (bound i N hn δ hd a y hit ha (hh i) g ?_ w hw v hv j)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hg

#print axioms threeShiftPoleEtaFamilyN7
end Q484.MixedSlots
