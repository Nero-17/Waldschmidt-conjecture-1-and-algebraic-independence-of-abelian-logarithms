import Q484.Curve.SectionTwelvePullOrder

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
local notation "divC" => stollPrincipal C hxC π irr

/-- The zero divisor is computed by factoring the pulled-back local equations
as a unit times the indicated power of the uniformizer. -/
theorem sectionTwelvePullDegree
    (emptySection : ∃ D, stollSections C π irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C π irr D ≠ ⊥)
    {J : Type} (v : Pts → J → k) (w : J → F)
    (chart : ∀ x i, v x i ≠ 0 → w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) F u = w j / w i ∧ stollResidue C x u = v x j / v x i)
    (R : Pts →₀ ℤ)
    (frame : ∀ x, ∃ i, v x i ≠ 0 ∧ ∃ h : w i ≠ 0,
      R x = divC (Units.mk0 (w i) h)⁻¹ x)
    (a : J) (ha : ∃ x, v x a ≠ 0)
    (U : J → C.left.Opens) (s : ∀ i, Γ(C.left,U i))
    (mem : ∀ x i, pointSupport C x ∈ U i ↔ v x i ≠ 0)
    (value : ∀ x i (h : pointSupport C x ∈ U i),
      sectionValue (U i) (s i) x.left h = v x a / v x i) :
    ∃ E : Pts →₀ ℤ, stollDegree E = stollDegree R ∧
      ∀ (x : Pts) (i : J) (h : pointSupport C x ∈ U i),
        ∃ (n : ℕ) (u : (stollStalk C x)ˣ), E x = n ∧
          C.left.presheaf.germ (U i) _ h (s i) = u.val * π x ^ n := by
  obtain ⟨z,hz⟩ := ha
  let r := Units.mk0 (w a) (chart z a hz).1
  refine ⟨R + divC r,?_,?_⟩
  · rw [map_add,stollPrincipal_productFormula_existence C hxC π irr emptySection existsSection,add_zero]
  intro x i h
  have hi := (mem x i).mp h
  let b := Units.mk0 (w i) (chart x i hi).1
  let t := C.left.presheaf.germ (U i) _ h (s i)
  have ht : algebraMap (stollStalk C x) F t = (b⁻¹ * r).val := by
    have hh := sectionTwelvePullGerm C (U i) (s i) (w a / w i) (by
      intro y hy
      obtain ⟨u,hu,he⟩ := (chart y i ((mem y i).mp hy)).2 a
      exact ⟨u,hu,he.trans (value y i hy).symm⟩) x h
    exact hh.trans (by rw [div_eq_mul_inv,mul_comm]; rfl)
  have hn : t ≠ 0 := fun e => (b⁻¹ * r).ne_zero (by rw [← ht,e,map_zero])
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn (irr x)
  refine ⟨n,u,?_,hu⟩
  have he := stollPrincipal_normalized C hxC π irr x u n (b⁻¹ * r) (by rw [← hu,ht])
  rw [stollPrincipal_mul,Finsupp.add_apply] at he
  rw [Finsupp.add_apply,sectionTwelvePullOrder C hxC π irr v w chart R frame x i hi]
  exact he

end Q484.Curve

