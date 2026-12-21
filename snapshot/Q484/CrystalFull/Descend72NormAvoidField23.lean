import Q484.CrystalFull.Descend72NormAvoidDet23

namespace Q484.CrystalFull

/-- One finite coefficient field suffices for every translated kernel point.
The geometric field is algebraic over the original finite residue field. -/
theorem descend72NormAvoidField23 {F k G : Type*} [Field F] [Finite F]
    [Field k] [Algebra F k] [Algebra.IsAlgebraic F k] [Infinite k]
    [AddGroup G] (H : AddSubgroup G) [Finite H] (Y Z : G → k)
    (zeroZ : ∀ p, Z p = 0 → p = 0) (unit : Y 0 ≠ 0) :
    ∃ L : IntermediateField F k, Finite L ∧
      ∃ b : L, (∀ p ∈ H, ∀ q ∈ H, Y (p + q) + (b : k) * Z (p + q) ≠ 0) ∧
        ∀ (R : Type*) [CommRing R] (ρ : R →+* L), Function.Surjective ρ →
          ∃ β : R, ρ β = b ∧
            ∀ p ∈ H, ∀ q ∈ H, Y (p + q) + (ρ β : k) * Z (p + q) ≠ 0 := by
  obtain ⟨b, hb⟩ := descend72NormAvoidKernelN7 H Y Z (fun p _ hz => by
    rw [zeroZ p hz]
    exact unit)
  let L := IntermediateField.adjoin F ({b} : Set k)
  haveI : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional
      ((Algebra.IsAlgebraic.isAlgebraic (R := F) b).isIntegral)
  haveI : Finite L := Module.finite_of_finite F
  let c : L := ⟨b, IntermediateField.subset_adjoin F _ (Set.mem_singleton b)⟩
  refine ⟨L, inferInstance, c, hb, ?_⟩
  intro R _ ρ surj
  obtain ⟨β, hβ⟩ := surj c
  refine ⟨β, hβ, ?_⟩
  rw [hβ]
  exact hb

#print axioms descend72NormAvoidField23
end Q484.CrystalFull
