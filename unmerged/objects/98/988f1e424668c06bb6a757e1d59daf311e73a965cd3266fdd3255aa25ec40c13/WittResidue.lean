import Mathlib

namespace Q484.Height
open IsLocalRing Polynomial

variable (l : ℕ) [Fact l.Prime] {k : Type*} [Field k] [CharP k l]
    [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k]

theorem witt_teich_integral (a : k) : IsIntegral ℤ (WittVector.teichmuller l a) := by
  by_cases ha : a = 0
  · rw [ha,WittVector.teichmuller_zero]
    exact isIntegral_zero
  let E := Algebra.adjoin (ZMod l) ({a} : Set k)
  letI : Module.Finite (ZMod l) E :=
    Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral a)
  letI : Finite E := Module.finite_of_finite (ZMod l)
  letI : Fintype E := Fintype.ofFinite E
  let b : E := ⟨a,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hb : b ≠ 0 := fun h => ha (congrArg Subtype.val h)
  let u : Eˣ := (isUnit_iff_ne_zero.mpr hb).unit
  have he : a ^ Fintype.card Eˣ = 1 := by
    exact congrArg (fun z : Eˣ => (z.val : k)) (pow_card_eq_one u)
  apply IsIntegral.of_pow (Fintype.card_pos (α := Eˣ))
  rw [← map_pow, he, map_one]
  exact isIntegral_one

variable [IsAlgClosed k]

theorem witt_subring_residue (R : Subalgebra ℤ (WittVector l k)) [IsLocalRing R]
    (mem : ∀ x : R, x ∈ maximalIdeal R ↔ (x : WittVector l k) ∈ maximalIdeal (WittVector l k))
    (inc : ∀ a : k, WittVector.teichmuller l a ∈ R) :
    Nonempty (ResidueField R ≃+* k) := by
  let f : R →+* k := WittVector.constantCoeff.comp R.val.toRingHom
  have hs : Function.Surjective f := fun a => ⟨⟨_,inc a⟩,rfl⟩
  have he : maximalIdeal (WittVector l k) = Ideal.span {(l : WittVector l k)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible l)
  have hker : RingHom.ker f = maximalIdeal R := by
    ext x
    rw [mem,he,← WittVector.ker_constantCoeff]
    rfl
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hs)⟩

end Q484.Height
