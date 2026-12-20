import Q484.JointCrystal.CurveBaerPointSum
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout
variable {L : Type} [Field L]

theorem entry75JinBaerKappa {T H A : Over (Spec (.of L))}
    [GrpObj T] [IsCommMonObj T] [GrpObj H] [IsCommMonObj H] [GrpObj A] [IsCommMonObj A]
    (q : H ⟶ A) [IsMonHom q] (b : T ⟶ H) [Mono b] [IsMonHom b]
    (zero : b ≫ q = 1)
    (ker : ∀ U (z : U ⟶ H), z ≫ q = 1 → ∃ t, t ≫ b = z)
    (θ : Additive Lˣ ≃+ fieldRows T L) :
    ∃ κ : (mapFieldPoints (L := L) q).ker ≃+ Additive Lˣ,
      ∀ z, mapFieldPoints b (θ (κ z)) = z.val := by
  let l : fieldRows T L →+ (mapFieldPoints (L := L) q).ker :=
    (mapFieldPoints b).codRestrict _ (fun t => by
      change Additive.ofMul ((t.toMul ≫ b) ≫ q) = Additive.ofMul (1 : _ ⟶ A)
      rw [Category.assoc,zero,MonObj.comp_one])
  have hl : Function.Bijective l := by
    constructor
    · intro x y h
      apply Additive.toMul.injective
      apply (cancel_mono b).mp
      exact congrArg (fun t : (mapFieldPoints (L := L) q).ker => t.val.toMul) h
    · intro x
      obtain ⟨t,ht⟩ := ker _ x.val.toMul (congrArg Additive.toMul
        (show mapFieldPoints q x.val = 0 from x.property))
      exact ⟨Additive.ofMul t,Subtype.ext (congrArg Additive.ofMul ht)⟩
  let e := AddEquiv.ofBijective l hl
  refine ⟨e.symm.trans θ.symm,?_⟩
  intro z
  change mapFieldPoints b (θ (θ.symm (e.symm z))) = _
  rw [θ.apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply z)

#print axioms entry75JinBaerKappa
end Q484.JointCrystal
