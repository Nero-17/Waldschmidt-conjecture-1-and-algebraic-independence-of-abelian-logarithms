import Q484.HeightComplex.MarkedSectionChange
import Q484.HeightFull.MarkedUnitGroundDescent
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

theorem markedSectionFamilyDescent [Infinite (schemePoints B O)] {I : Type} {J : I → Type}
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

    (π₀ : ∀ i j, schemePoints (T i j) O →+ schemePoints B O)
    (κ₀ : ∀ i j, (π₀ i j).ker ≃+ Additive Lˣ)
    (π : ∀ i j, schemePoints (T i j) U →+ schemePoints B U)
    (κ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
    (inc : ∀ i j, schemeTorus L Unit ⟶ T i j)
    (hi₀ : ∀ i j a, ((κ₀ i j).symm a).val.toMul = unitSections L Unit (fun _ => a) ≫ inc i j)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j)
    (hs₀ : ∀ i j a, π₀ i j (s₀ i j a) = a) (hs : ∀ i j a, π i j (S i j a) = a)
    (μ₀ : ∀ i, J i → schemePoints B O → schemePoints B O → Additive Lˣ)
    (muF : ∀ i, J i → schemePoints B U → schemePoints B U → Additive Fˣ)
    (hmuF : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change π i j _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = muF i j a b)
    (compat : ∀ i j a b, Additive.ofMul (Units.map (algebraMap L F).toMonoidHom
      (μ₀ i j a b).toMul) = muF i j (ι a) (ι b)) :
    ∃ (secK : ∀ i j, schemePoints B O → schemePoints (T i j) O)
      (hsK : ∀ i j a, π₀ i j (secK i j a) = a),
      (∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
        ∃ u : O ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (secK i j b).toMul) ∧
      (∀ i j b, restrictPoints (T i j) (fieldPointArrow L F) (secK i j b) = S i j (ι b)) ∧
      (∀ i j a b, κ₀ i j ⟨secK i j a + secK i j b - secK i j (a+b), by
        change π₀ i j _ = 0; rw [map_sub,map_add,hsK,hsK,hsK,sub_self]⟩ = μ₀ i j a b) := by
  have get (i : I) (j : J i) :
      ∃ (t : schemePoints B O → schemePoints (T i j) O) (ht : ∀ a, π₀ i j (t a) = a),
        (∀ b, b ∉ ({0,P i j,-P i j} : Set (schemePoints B O)) → t b = s₀ i j b) ∧
        (∀ b, restrictPoints (T i j) (fieldPointArrow L F) (t b) = S i j (ι b)) ∧
        (∀ a b, κ₀ i j ⟨t a+t b-t (a+b), by
          change π₀ i j _ = 0; rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = μ₀ i j a b) := by
    let bad : Set (schemePoints B O) := {0, P i j, -P i j}
    have hf : bad.Finite := by unfold bad; exact ((Set.finite_singleton _).insert _).insert _
    refine Q484.HeightFull.markedGroundDescent ι (restrictPoints (T i j) (fieldPointArrow L F))
      (π₀ i j) (π i j) (κ₀ i j) (κ i j) (s₀ i j) (S i j) (hs₀ i j) (hs i j)
      (μ₀ i j) (muF i j) (hmuF i j)
      (fun m => Additive.ofMul (Units.map (algebraMap L F).toMonoidHom m.toMul)) ?_
      (fun m => markedKernelChange (π₀ i j) (κ₀ i j) (π i j) (κ i j) (inc i j)
        (hi₀ i j) (hi i j) m.toMul) (compat i j) bad hf ?_
    · intro a b h
      apply Additive.toMul.injective
      apply Units.ext
      exact (algebraMap L F).injective (congrArg (fun x : Additive Fˣ => (x.toMul : F)) h)
    intro b hb
    simp only [bad,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hb
    exact markedSectionGood P s₀ S Op incl secT chart₀ chartT i j b hb.1 hb.2.1 hb.2.2
  
  choose secK hsK agree same law using get
  refine ⟨secK,hsK,?_,same,law⟩
  intro i j b h0 h1 h2
  rw [agree i j b (by simp [h0,h1,h2])]
  exact chart₀ i j b h0 h1 h2
#print axioms markedSectionFamilyDescent
end Q484.Height
