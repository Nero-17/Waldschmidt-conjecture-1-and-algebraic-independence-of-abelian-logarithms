import Q484.HeightFull.TorusChange
import Q484.Geometry.Points
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [Field F] [Algebra L F]
    {B : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (fieldSpecMap L F)
local notation "ι" => restrictPoints B (fieldPointArrow L F)

theorem markedSectionGood {I : Type} {J : I → Type}
    {T : ∀ i, J i → Over (Spec (.of L))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (P : ∀ i, J i → schemePoints B O)
    (s₀ : ∀ i j, schemePoints B O → schemePoints (T i j) O)
    (S : ∀ i j, schemePoints B U → schemePoints (T i j) U)
    (Op : ∀ i, J i → Over (Spec (.of L))) (incl : ∀ i j, Op i j ⟶ B) [∀ i j, Mono (incl i j)]
    (secT : ∀ i j, Op i j ⟶ T i j)
    (chart₀ : ∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
       ∃ u : O ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (s₀ i j b).toMul)
    (chartT : ∀ i j b, b ≠ 0 → b ≠ ι (P i j) → b ≠ -ι (P i j) →
       ∃ u : U ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (S i j b).toMul)
    (i : I) (j : J i) (b : schemePoints B O) (h0 : b ≠ 0) (h1 : b ≠ P i j) (h2 : b ≠ -P i j) :
    restrictPoints (T i j) (fieldPointArrow L F) (s₀ i j b) = S i j (ι b) := by
  have inj := fieldPoints_injective L F B
  obtain ⟨u,hu,hs⟩ := chart₀ i j b h0 h1 h2
  obtain ⟨v,hv,ht⟩ := chartT i j (ι b) ((map_ne_zero_iff _ inj).mpr h0)
    (inj.ne h1) (by rw [← map_neg]; exact inj.ne h2)
  have he : fieldPointArrow L F ≫ u = v := by
    apply (cancel_mono (incl i j)).mp
    rw [Category.assoc,hu,hv]
    rfl
  apply Additive.toMul.injective
  change fieldPointArrow L F ≫ (s₀ i j b).toMul = _
  rw [← hs,← Category.assoc,he,ht]

theorem markedKernelChange {T : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T]
    (π₀ : schemePoints T O →+ schemePoints B O) (κ₀ : π₀.ker ≃+ Additive Lˣ)
    (π : schemePoints T U →+ schemePoints B U) (κ : π.ker ≃+ Additive Fˣ)
    (inc : schemeTorus L Unit ⟶ T)
    (hi₀ : ∀ a, (κ₀.symm a).val.toMul = unitSections L Unit (fun _ => a) ≫ inc)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc)
    (a : Lˣ) :
    restrictPoints T (fieldPointArrow L F) (κ₀.symm (Additive.ofMul a)).val =
      (κ.symm (Additive.ofMul (Units.map (algebraMap L F).toMonoidHom a))).val := by
  have hw : fieldPointArrow L F ≫ unitSections L Unit (fun _ => Additive.ofMul a) =
      unitPoint L F Unit (fun _ => Additive.ofMul (Units.map (algebraMap L F).toMonoidHom a)) :=
    Over.OverMorphism.ext (unitSections_change L F Unit (fun _ => Additive.ofMul a))
  apply Additive.toMul.injective
  change fieldPointArrow L F ≫ (κ₀.symm (Additive.ofMul a)).val.toMul = _
  rw [hi₀,← Category.assoc,hw,hi]
#print axioms markedSectionGood
#print axioms markedKernelChange
end Q484.Height
