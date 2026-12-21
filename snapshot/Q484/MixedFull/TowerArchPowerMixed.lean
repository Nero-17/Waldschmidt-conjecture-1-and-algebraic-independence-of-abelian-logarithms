import Q484.MixedFull.TowerArchPower
import Q484.Mixed.VectorTower
import Q484.Mixed.VectorEmbedding
import Q484.Mixed.ComplexTorus
import Q484.Readout.ComplexTower

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division
open Q484.Main Q484.Projection.ProjectiveChart Q484.PositiveSection

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem towerPureLabel {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {T : Type} [Fintype T]
    {n N : ℕ} [NeZero N] (F : IntermediateField K Ω)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w) :
    ∃ pureLabel : (Fin n → ZMod N) →+ fieldRows E.total F,
      (∀ v, (label v).1 = pureLabel (fun i => v (.inl i))) ∧ Function.Injective pureLabel ∧
      ∀ v, towerPoints K Ω ℂ E.total (towerPoints K F Ω E.total (label v).1) =
        periodValue expE N (fun i => v (.inl i)) := by
  let lift : (Fin n → ZMod N) →+ (Fin n ⊕ T → ZMod N) := {
    toFun := fun a => Sum.elim a 0
    map_zero' := by funext j; cases j <;> rfl
    map_add' := by intro a b; funext j; cases j <;> simp }
  let pureLabel : (Fin n → ZMod N) →+ fieldRows E.total F :=
    (AddMonoidHom.fst _ _).comp (label.comp lift)
  let k := (towerPoints K Ω ℂ E.total).comp (towerPoints K F Ω E.total)
  have ki : Function.Injective k :=
    (complexTower_injective Ω E).comp (towerPoints_injective K F Ω E.total)
  have he (v : Fin n ⊕ T → ZMod N) :
      k (label v).1 = periodValue expE N (fun i => v (.inl i)) := congrArg Prod.fst (hl v)
  have ht (a : Fin n → ZMod N) : k (pureLabel a) = periodValue expE N a := he (lift a)
  refine ⟨pureLabel,fun v => ki ((he v).trans (ht _).symm),?_,he⟩
  intro a b hab
  apply periodMap_injective expE ker N
  exact (ht a).symm.trans ((congrArg k hab).trans (ht b))

theorem towerArchPowerMixed {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx T : Type} [Fintype T] [Fintype ρ] [Fintype Idx]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (R : E.points × Additive (T → Kˣ)) (params : E.parameters (Fin n)) (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    (hn : 0 < n) :
    ∃ (δ : ℝ) (height : ℕ), 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N] (F : IntermediateField K Ω) [NumberField F]
    (Q : vectorPoints E T F) (_ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w),
    ∃ pureLabel : (Fin n → ZMod N) →+ fieldRows E.total F,
      (∀ v, (label v).1 = pureLabel (fun i => v (.inl i))) ∧ Function.Injective pureLabel ∧
      ∀ {q : ℕ}, q ≤ ⌊(N : ℝ)^δ⌋₊ →
      ∃ arch : InfinitePlace F → FullGrid (Fin n) N → Prop,
        (∀ l x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ arch l (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        ∀ l x, arch l x → rowHeight C Q.1 pureLabel x l.embedding ≤ (N : ℝ)^height := by
  obtain ⟨δ,height,hδ,hδ',ha⟩ := towerArchPower C R params hc bost f i hi hC hn
  refine ⟨δ,height,hδ,hδ',?_⟩
  filter_upwards [ha] with N h
  intro inst F nf Q hQ label expE ker hl
  obtain ⟨pureLabel,hpure,hinj,he⟩ := towerPureLabel F label expE ker hl
  refine ⟨pureLabel,hpure,hinj,?_⟩
  exact h Q hQ label pureLabel hpure expE ker
    (fun x => towerPoints K Ω ℂ E.total (towerPoints K F Ω E.total x)) he

#print axioms towerPureLabel
#print axioms towerArchPowerMixed
end Q484.Mixed
