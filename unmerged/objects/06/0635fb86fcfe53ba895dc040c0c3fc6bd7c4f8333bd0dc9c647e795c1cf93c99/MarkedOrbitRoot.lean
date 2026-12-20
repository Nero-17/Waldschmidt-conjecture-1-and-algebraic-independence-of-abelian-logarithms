import Q484.Division.Minimal
import Q484.Height.RootTower
import Q484.Height.ColumnSplitField
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division
attribute [-instance] IntermediateField.instSMulSubtypeMem
set_option maxHeartbeats 800000
variable {K Ω J : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]

theorem markedOrbitRoot [Nonempty J] (F : IntermediateField K Ω)
    (N : ℕ) [NeZero N] (hn : 1 < N)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω) (hi : Function.Injective i)
    (gal : ∀ (σ : Ω ≃ₐ[K] Ω) (z : Ωˣ), σ • i (fun _ => Additive.ofMul z) =
      i (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z)))
    (split : Function.Surjective (torsionProjection N (towerPoints K F Ω G))) :
    ∃ σF : F →ₐ[ℚ] ℂ,
      (∀ x, σF (algebraMap K F x) = algebraMap K ℂ x) ∧
      (letI : Algebra F ℂ := σF.toRingHom.toAlgebra
       IsScalarTower F Ω ℂ) ∧
      ∃ ζ : F, σF ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 := by
  let τ : Ω →ₐ[K] ℂ := IsScalarTower.toAlgHom K Ω ℂ
  let z := canonicalRoot Ω N (NeZero.ne N)
  have hz : z ^ N = 1 := (canonicalRoot_primitive Ω N (NeZero.ne N)).pow_eq_one
  have ht : N • i (fun _ => Additive.ofMul z) = 0 := by
    rw [← map_nsmul,← map_zero i]
    apply congrArg i
    funext j
    exact congrArg Additive.ofMul hz
  obtain ⟨y,hy⟩ := split ⟨_,ht⟩
  have he : towerPoints K F Ω G y.val = i (fun _ => Additive.ofMul z) :=
    congrArg Subtype.val hy
  have mem : (z : Ω) ∈ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F,IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hf := fixingSubgroup_smul_tower G F σ hσ y.val
    rw [he,gal] at hf
    exact congrArg (fun a : Additive Ωˣ => (a.toMul : Ω))
      (congrFun (hi hf) (Classical.arbitrary J))
  let ρ : F →ₐ[K] ℂ := τ.comp F.val
  let σF := ρ.toRingHom.toRatAlgHom
  refine ⟨σF,fun x => ρ.commutes x,?_,⟨z,mem⟩,?_,?_⟩
  · letI : Algebra F ℂ := σF.toRingHom.toAlgebra
    constructor
    intro x y w
    change algebraMap Ω ℂ ((x : Ω) * y) * w = algebraMap Ω ℂ (x : Ω) * (algebraMap Ω ℂ y * w)
    rw [map_mul,mul_assoc]
  · haveI : Fact (1 < N) := ⟨hn⟩
    change algebraMap Ω ℂ (canonicalRoot Ω N (NeZero.ne N) : Ω) = _
    rw [canonicalRoot_spec,ZMod.stdAddChar_apply,ZMod.toCircle_apply,ZMod.val_one]
    simp
  · apply F.val.injective
    rw [map_pow,map_one]
    exact congrArg (fun a : Ωˣ => (a : Ω)) hz

#print axioms markedOrbitRoot
end Q484.Height
