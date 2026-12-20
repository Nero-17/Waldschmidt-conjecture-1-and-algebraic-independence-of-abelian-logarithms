import Q484.AddChange.Cost
namespace Q484.HeightFull
open Q484.AddChange Q484.Local
open scoped Classical
variable {Ω : Type} [Field Ω] [CharZero Ω]

private theorem heightDescent {F : Type} [Field F] [NumberField F] (f : F →+* Ω) (x : F) :
    ∃ g : IntermediateField.adjoin ℚ ({f x} : Set Ω) →+* F, ∀ a, f (g a) = a.val := by
  let L := IntermediateField.adjoin ℚ ({f x} : Set Ω)
  have inc : L ≤ f.toRatAlgHom.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ rfl
    exact ⟨x,rfl⟩
  have pre (a : L) : ∃ z, f z = a.val := inc a.property
  choose g hg using pre
  exact ⟨{ toFun := g
           map_zero' := f.injective (by rw [hg,map_zero]; rfl)
           map_one' := f.injective (by rw [hg,map_one]; rfl)
           map_add' := fun a b => f.injective (by rw [hg,map_add,hg,hg]; rfl)
           map_mul' := fun a b => f.injective (by rw [hg,map_mul,hg,hg]; rfl) },hg⟩

theorem chainAbsoluteHeightAux (Ω : Type) [Field Ω] [CharZero Ω]
    (change : ∀ {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
      (x : F), affineHeight (fun _ : Unit => algebraMap F L x) = affineHeight (fun _ : Unit => x)) :
    ∃ h : Ω → ℝ, (∀ x, 0 ≤ h x) ∧ ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x) := by
  let value (z : Ω) (hz : IsIntegral ℚ z) : ℝ :=
    let L := IntermediateField.adjoin ℚ ({z} : Set Ω)
    letI : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hz
    letI : NumberField L := {}
    affineHeight (fun _ : Unit => (⟨z,IntermediateField.subset_adjoin _ _ (Set.mem_singleton z)⟩ : L))
  refine ⟨fun z => if hz : IsIntegral ℚ z then value z hz else 0,?_,?_⟩
  · intro z
    dsimp only
    split
    · rename_i hz
      letI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({z} : Set Ω)) := IntermediateField.adjoin.finiteDimensional hz
      letI : NumberField (IntermediateField.adjoin ℚ ({z} : Set Ω)) := {}
      unfold value
      dsimp only
      refine le_trans ?_ (cost_le_affineHeight _ ∅)
      unfold coefficientCost
      rw [Finset.sum_empty,zero_add]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (logSize_nonneg _ _)
    · exact le_rfl
  intro F _ _ f x
  have hx : IsIntegral ℚ (f x) := (Algebra.IsIntegral.isIntegral (R:=ℚ) x).map f.toRatAlgHom
  dsimp only
  rw [dif_pos hx]
  let L := IntermediateField.adjoin ℚ ({f x} : Set Ω)
  letI : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hx
  letI : NumberField L := {}
  obtain ⟨g,hg⟩ := heightDescent f x
  letI : Algebra L F := g.toAlgebra
  let a : L := ⟨f x,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have ga : algebraMap L F a = x := f.injective (hg a)
  exact (change (L:=F) a).symm.trans (by rw [ga])
#print axioms chainAbsoluteHeightAux
end Q484.HeightFull



