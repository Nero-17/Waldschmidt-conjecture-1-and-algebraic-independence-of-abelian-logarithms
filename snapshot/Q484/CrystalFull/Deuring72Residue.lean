import Q484.Crystal.TraceResidueClosed

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

variable {K L : Type*} [Field K] [Field L] (C : ValuationSubring L) (i : K →+* L)

noncomputable def deuring72_inclusion : C.comap i →+* C :=
  (i.comp (C.comap i).toSubring.subtype).codRestrict C.toSubring (fun x => x.property)

instance deuring72_inclusion_local : IsLocalHom (deuring72_inclusion C i) := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have he : i x.val * y.val = 1 := congrArg Subtype.val hy
  have hn : x.val ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul] at he
    exact zero_ne_one he
  refine isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩
  change i x.val⁻¹ ∈ C
  rw [map_inv₀, inv_eq_of_mul_eq_one_right he]
  exact y.property

private theorem deuring72_residue_bijective {F D : Type*} [Field F] [Field D]
    [IsAlgClosed F] (f : F →+* D) (p : ℕ) [Fact p.Prime] [CharP D p]
    [Algebra (ZMod p) D] [Algebra.IsAlgebraic (ZMod p) D] :
    Function.Bijective f := by
  letI : CharP F p := by
    constructor
    intro n
    rw [← f.injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff D p]
  letI : Algebra (ZMod p) F := ZMod.algebra _ _
  letI : Algebra F D := f.toAlgebra
  letI : IsScalarTower (ZMod p) F D :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : Algebra.IsAlgebraic F D := Algebra.IsAlgebraic.tower_top (K := ZMod p) F
  have hb : Function.Bijective (algebraMap F D) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact hb

theorem deuring72_residue_equiv [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField C) p] [Algebra (ZMod p) (ResidueField C)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField C)] :
    ∃ e : ResidueField (C.comap i) ≃+* ResidueField C, ∀ x : C.comap i,
      e (residue _ x) = residue C (deuring72_inclusion C i x) := by
  letI : IsAlgClosed (ResidueField (C.comap i)) := trace_residue_closed _
  let f := ResidueField.map (deuring72_inclusion C i)
  exact ⟨RingEquiv.ofBijective f (deuring72_residue_bijective f p),
    fun x => ResidueField.map_residue (deuring72_inclusion C i) x⟩

#print axioms deuring72_residue_equiv

end Q484.CrystalFull
