import Q484.HeightComplex.MarkedSectionChange
import Q484.HeightFull.MarkedUnitGroundDescent
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [Field F] [Algebra L F]
    {B T Op : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B] [GrpObj T] [IsCommMonObj T]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (fieldSpecMap L F)
local notation "jB" => restrictPoints B (fieldPointArrow L F)

theorem markedGroundGlobal [Infinite (schemePoints B O)]
    (p₀ : schemePoints T O →+ schemePoints B O) (κ₀ : p₀.ker ≃+ Additive Lˣ)
    (p : schemePoints T U →+ schemePoints B U) (κ : p.ker ≃+ Additive Fˣ)
    (inc : schemeTorus L Unit ⟶ T)
    (hi₀ : ∀ a, (κ₀.symm a).val.toMul = unitSections L Unit (fun _ => a) ≫ inc)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc)
    (P : schemePoints B O) (incl : Op ⟶ B) [Mono incl] (secT : Op ⟶ T)
    (S : schemePoints B U → schemePoints T U) (hs : ∀ a, p (S a) = a)
    (chartT : ∀ b, b ≠ 0 → b ≠ jB P → b ≠ -jB P →
       ∃ v : U ⟶ Op, v ≫ incl = b.toMul ∧ v ≫ secT = (S b).toMul)
    (coeff₀ : schemePoints B O → schemePoints B O → Additive Lˣ)
    (coeff : schemePoints B U → schemePoints B U → Additive Fˣ)
    (hcoeff : ∀ a b, κ ⟨S a+S b-S (a+b), by
      change p _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = coeff a b)
    (compat : ∀ a b, Units.map (algebraMap L F).toMonoidHom (coeff₀ a b).toMul =
      (coeff (jB a) (jB b)).toMul)
    (ground : ∃ s₀ : schemePoints B O → schemePoints T O, (∀ a, p₀ (s₀ a) = a) ∧
      ∀ b, b ≠ 0 → b ≠ P → b ≠ -P →
        ∃ u : O ⟶ Op, u ≫ incl = b.toMul ∧ u ≫ secT = (s₀ b).toMul) :
    ∃ (secK : schemePoints B O → schemePoints T O) (hsK : ∀ a, p₀ (secK a) = a),
      (∀ b, b ≠ 0 → b ≠ P → b ≠ -P →
        ∃ u : O ⟶ Op, u ≫ incl = b.toMul ∧ u ≫ secT = (secK b).toMul) ∧
      (∀ a, restrictPoints T (fieldPointArrow L F) (secK a) = S (jB a)) ∧
      ∀ a b, κ₀ ⟨secK a+secK b-secK (a+b), by
        change p₀ _ = 0; rw [map_sub,map_add,hsK,hsK,hsK,sub_self]⟩ = coeff₀ a b := by
  obtain ⟨s₀,hs₀,chart₀⟩ := ground
  let f := fun a : Additive Lˣ => Additive.ofMul (Units.map (algebraMap L F).toMonoidHom a.toMul)
  have inj : Function.Injective f := by
    intro a b he
    apply Additive.toMul.injective
    apply Units.ext
    apply (algebraMap L F).injective
    exact congrArg (fun x : Additive Fˣ => (x.toMul : F)) he
  have good (b : schemePoints B O) (hb : b ∉ ({0,P,-P} : Set (schemePoints B O))) :
      restrictPoints T (fieldPointArrow L F) (s₀ b) = S (jB b) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hb
    have hj := fieldPoints_injective L F B
    obtain ⟨u,hu,hv⟩ := chart₀ b hb.1 hb.2.1 hb.2.2
    obtain ⟨v,hv',hw⟩ := chartT (jB b) ((map_ne_zero_iff _ hj).mpr hb.1)
      (hj.ne hb.2.1) (by rw [← map_neg]; exact hj.ne hb.2.2)
    have he : fieldPointArrow L F ≫ u = v := by
      apply (cancel_mono incl).mp
      rw [Category.assoc,hu,hv']
      rfl
    apply Additive.toMul.injective
    change fieldPointArrow L F ≫ (s₀ b).toMul = _
    rw [← hv,← Category.assoc,he,hw]
  obtain ⟨s,hS,agree,same,law⟩ := markedGroundDescent jB (restrictPoints T (fieldPointArrow L F))
    p₀ p κ₀ κ s₀ S hs₀ hs coeff₀ coeff hcoeff f inj (fun a => markedKernelChange p₀ κ₀ p κ inc hi₀ hi a.toMul)
    (fun a b => Additive.toMul.injective (compat a b)) {0,P,-P} (by simp) good
  refine ⟨s,hS,?_,same,law⟩
  intro b h₀ h₁ h₂
  rw [agree b (by simp [h₀,h₁,h₂])]
  exact chart₀ b h₀ h₁ h₂
#print axioms markedGroundGlobal
end Q484.HeightFull

