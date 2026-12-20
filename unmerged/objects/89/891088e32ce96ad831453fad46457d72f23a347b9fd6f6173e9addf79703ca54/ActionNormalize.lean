import Q484.HeightFull.MarkedUnitChartSectionEq
import Q484.HeightFull.LineKernel
import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height

variable {K : Type} [Field K] {B T U : Over (Spec (CommRingCat.of K))}
    [GrpObj B] [GrpObj T] [IsCommMonObj B] [IsCommMonObj T]
local notation "base" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

noncomputable def actionNormalize (s : U ⟶ T) (t₀ : base ⟶ T) : U ⟶ T :=
  ((Additive.ofMul s : schemePoints T U) - restrictPoints T (lineBase U) (Additive.ofMul t₀)).toMul

theorem action_normalize_section (π : T ⟶ B) [IsMonHom π] (incl : U ⟶ B)
    (s : U ⟶ T) (hs : s ≫ π = incl) (t₀ : base ⟶ T) (ht₀ : t₀ ≫ π = 1) :
    actionNormalize s t₀ ≫ π = incl := by
  let p : schemePoints T U →+ schemePoints B U :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (x.toMul ≫ π))
      (fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul π))
  have zero : p (restrictPoints T (lineBase U) (Additive.ofMul t₀)) = 0 := by
    apply Additive.toMul.injective
    change (lineBase U ≫ t₀) ≫ π = 1
    rw [Category.assoc, ht₀, MonObj.comp_one]
  apply Additive.ofMul.injective
  change p (Additive.ofMul s - restrictPoints T (lineBase U) (Additive.ofMul t₀)) = _
  rw [map_sub,zero,sub_zero]
  exact congrArg Additive.ofMul hs

theorem action_normalize_points (s : U ⟶ T) (t₀ : base ⟶ T)
    {V : Over (Spec (CommRingCat.of K))} (u : V ⟶ U) (v : V ⟶ base) :
    (Additive.ofMul (u ≫ actionNormalize s t₀) : schemePoints T V) =
      Additive.ofMul (u ≫ s) - restrictPoints T v (Additive.ofMul t₀) := by
  change restrictPoints T u (Additive.ofMul s - restrictPoints T (lineBase U) (Additive.ofMul t₀)) = _
  rw [map_sub]
  congr 1
  apply Additive.toMul.injective
  change u ≫ lineBase U ≫ t₀ = v ≫ t₀
  rw [← Category.assoc, lineBase_unique (u ≫ lineBase U) v]

theorem action_normalize_eval (s : U ⟶ T) (t₀ : base ⟶ T)
    {L : Type} [Field L] [Algebra K L] (u : Over.mk (fieldSpecMap K L) ⟶ U) :
    (Additive.ofMul (u ≫ actionNormalize s t₀) : schemePoints T (Over.mk (fieldSpecMap K L))) =
      Additive.ofMul (u ≫ s) - restrictPoints T (fieldPointArrow K L) (Additive.ofMul t₀) :=
  action_normalize_points s t₀ u (fieldPointArrow K L)

theorem action_normalize_origin (s : U ⟶ T) (u₀ : base ⟶ U)
    {L : Type} [Field L] [Algebra K L] :
    (Additive.ofMul ((fieldPointArrow K L ≫ u₀) ≫ actionNormalize s (u₀ ≫ s)) :
      schemePoints T (Over.mk (fieldSpecMap K L))) = 0 := by
  rw [action_normalize_eval, Category.assoc]
  exact sub_self _

theorem action_normalize_at (π : T ⟶ B) [IsMonHom π] (incl : U ⟶ B)
    (s : U ⟶ T) (hs : s ≫ π = incl) (u₀ : base ⟶ U) (hu : u₀ ≫ incl = 1) :
    actionNormalize s (u₀ ≫ s) ≫ π = incl ∧ u₀ ≫ actionNormalize s (u₀ ≫ s) = 1 := by
  refine ⟨action_normalize_section π incl s hs _ (by rw [Category.assoc, hs, hu]), ?_⟩
  apply Additive.ofMul.injective
  rw [action_normalize_points s _ u₀ (𝟙 base)]
  change Additive.ofMul (u₀ ≫ s) - Additive.ofMul (𝟙 base ≫ u₀ ≫ s) = (0 : schemePoints T base)
  rw [Category.id_comp,sub_self]

variable [Algebra K ℂ]
local notation "E" => schemePoints B (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

theorem action_normalize_choice (π : T ⟶ B) [IsMonHom π] (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl) (pC : G →+ E)
    (hp : ∀ y, (pC y).toMul = y.toMul ≫ π) (surj : Function.Surjective pC)
    (t₀ : base ⟶ T) (ht₀ : t₀ ≫ π = 1) :
    ∃ b : E → G, (∀ a, pC (b a) = a) ∧
      (∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U,
        b (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ actionNormalize s t₀)) ∧
      (∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U,
        b (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s) -
          restrictPoints T (fieldPointArrow K ℂ) (Additive.ofMul t₀)) := by
  obtain ⟨b,hb,chart⟩ := Q484.HeightFull.markedChartSectionChoice π incl (actionNormalize s t₀)
    (action_normalize_section π incl s hs t₀ ht₀) pC hp surj
  exact ⟨b,hb,chart,fun u => (chart u).trans (action_normalize_eval s t₀ u)⟩

#print axioms action_normalize_choice
#print axioms action_normalize_section
#print axioms action_normalize_eval
#print axioms action_normalize_origin
#print axioms action_normalize_at
end Q484.Height


