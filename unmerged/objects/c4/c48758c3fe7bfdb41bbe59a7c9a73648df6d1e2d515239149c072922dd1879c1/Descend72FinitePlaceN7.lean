import Q484.CrystalFull.Descend72RootModelN7
import Q484.Crystal.SliceIntegral
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve

theorem descend72FinitePlaceN7 {F K k : Type*}
    [Field F] [NormedField K] [Field k] [Algebra F K]
    (M : IntermediateField F K) (B : Subring K) [IsLocalRing B]
    (hB : ∀ x : K, x ∈ B ↔ x ∈ M ∧ ‖x‖ ≤ 1)
    (C : ValuationSubring K) (hC : ∀ x : K, x ∈ C ↔ ‖x‖ ≤ 1)
    (τ : ResidueField C ≃+* k) :
    ∃ (ρ : B →+* C) (π : ResidueField B →+* k),
      (∀ x : B, (ρ x : K) = (x : K)) ∧ IsLocalHom ρ ∧
      (τ.toRingHom.comp (residue C)).comp ρ = π.comp (residue B) := by
  let ρ : B →+* C := B.subtype.codRestrict C.toSubring
    (fun x => (hC _).mpr ((hB _).mp x.property).2)
  haveI hl : IsLocalHom ρ := by
    constructor
    intro x hx
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    have xy : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
    have hn : (x : K) ≠ 0 := by
      intro he
      rw [he,zero_mul] at xy
      exact zero_ne_one xy
    have hm := M.inv_mem ((hB _).mp x.property).1
    have h : (x : K)⁻¹ ∈ B := by
      apply (hB _).mpr
      refine ⟨hm,?_⟩
      rw [inv_eq_of_mul_eq_one_right xy]
      exact (hC _).mp y.property
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,h⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩
  refine ⟨ρ,τ.toRingHom.comp (ResidueField.map ρ),fun _ => rfl,hl,?_⟩
  ext x
  simp only [RingHom.comp_apply,ResidueField.map_residue]

#print axioms descend72FinitePlaceN7
end Q484.CrystalFull
