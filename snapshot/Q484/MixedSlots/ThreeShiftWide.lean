import Mathlib

namespace Q484.MixedSlots

theorem threeShiftWide {G : Type*} [AddCommGroup G] (L : PeriodPair) (exp : ℂ →+ G)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice) (H : AddSubgroup G) [Finite H] :
    ∃ L' : PeriodPair, ∀ z, exp z ∈ H ↔ z ∈ L'.lattice := by
  classical
  let M : Submodule ℤ ℂ := (H.comap exp).toIntSubmodule
  have hmul (x : M) : Nat.card H • (x : ℂ) ∈ L.lattice := by
    rw [← ker, map_nsmul]
    let y : H := ⟨exp x, x.property⟩
    have hy : Nat.card H • y = 0 := card_nsmul_eq_zero'
    exact congrArg (fun a : H => (a : G)) hy
  let f : M → L.lattice := fun x => ⟨Nat.card H • (x : ℂ), hmul x⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.const_smul (Nat.card H)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have he : Nat.card H • (x : ℂ) = Nat.card H • (y : ℂ) :=
      congrArg (fun a : L.lattice => (a : ℂ)) h
    exact nsmul_right_injective (Nat.card_pos (α := H)).ne' he
  letI : DiscreteTopology M := DiscreteTopology.of_continuous_injective hc hi
  have hsub : (L.lattice : Set ℂ) ⊆ (M : Set ℂ) := by
    intro x hx
    change exp x ∈ H
    rw [(ker x).mpr hx]
    exact H.zero_mem
  letI : IsZLattice ℝ M := by
    constructor
    apply top_unique
    have htop : Submodule.span ℝ (L.lattice : Set ℂ) = ⊤ := IsZLattice.span_top
    exact htop ▸ (Submodule.span_mono (R := ℝ) hsub)
  letI : Module.Finite ℤ M := ZLattice.module_finite ℝ M
  letI : Module.Free ℤ M := ZLattice.module_free ℝ M
  let b := Module.finBasisOfFinrankEq ℤ M (n := 2) (by rw [ZLattice.rank ℝ M]; simp)
  let e := b.ofZLatticeBasis ℝ
  have he : LinearIndependent ℝ ![e 0, e 1] := by
    have hv : ![e 0, e 1] = ⇑e := by funext i; fin_cases i <;> rfl
    rw [hv]
    exact e.linearIndependent
  let P : PeriodPair := ⟨e 0, e 1, he⟩
  have hpe : ⇑P.basis = ⇑e := by
    funext i
    fin_cases i
    · exact P.basis_zero
    · exact P.basis_one
  have hp : P.lattice = M := by
    rw [P.lattice_eq_span_range_basis, hpe]
    exact b.ofZLatticeBasis_span ℝ
  refine ⟨P, fun z => ?_⟩
  rw [hp]
  exact Iff.rfl

#print axioms threeShiftWide
end Q484.MixedSlots
