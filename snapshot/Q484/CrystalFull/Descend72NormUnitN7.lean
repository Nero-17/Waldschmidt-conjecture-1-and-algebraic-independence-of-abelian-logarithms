import Mathlib

namespace Q484.CrystalFull

variable {k B : Type*} [Field k] [hk : IsAlgClosed k] [CommRing B] [Algebra k B]
  [hB : FiniteDimensional k B]

include hk hB

theorem descend72NormUnitN7 (x : B) (h : ∀ φ : B →ₐ[k] k, φ x ≠ 0) :
    IsUnit x := by
  classical
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({x} : Set B))
    (fun e => hn (Ideal.span_singleton_eq_top.mp e))
  letI : m.IsMaximal := hm
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  let φ : (B ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  have hx : Ideal.Quotient.mk m x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton x)))
  apply h (φ.comp (Ideal.Quotient.mkₐ k m))
  change φ (Ideal.Quotient.mk m x) = 0
  rw [hx, map_zero]

theorem descend72NormDetN7 (x : B) (h : ∀ φ : B →ₐ[k] k, φ x ≠ 0) :
    LinearMap.det (Algebra.lmul k B x) ≠ 0 := by
  exact (((descend72NormUnitN7 x h).map (Algebra.lmul k B)).map LinearMap.det).ne_zero

#print axioms descend72NormUnitN7
#print axioms descend72NormDetN7
end Q484.CrystalFull
