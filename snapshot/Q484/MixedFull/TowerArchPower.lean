import Q484.PositiveSection.LetterGoodArchPower
import Q484.Main.SimultaneousArchRate
import Q484.Mixed.VectorPoints
import Q484.Readout.Basis

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division
open Q484.Main Q484.Projection.ProjectiveChart Q484.PositiveSection

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem towerArchPower {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx T : Type} [Fintype ρ] [Fintype Idx]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (R : E.points × Additive (T → Kˣ)) (params : E.parameters (Fin n)) (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    (hn : 0 < n) :
    ∃ (δ : ℝ) (height : ℕ), 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F]
      (Q : vectorPoints E T F) (_ : N • Q = vectorMarked E T R)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (pureLabel : (Fin n → ZMod N) →+ fieldRows E.total F)
      (_ : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
      {G : Type} [AddCommGroup G] (expE : (Fin n → ℂ) →+ G)
      (_ : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
      (embed : fieldRows E.total F → G)
      (_ : ∀ v, embed (label v).1 = periodValue expE N (fun i => v (.inl i))),
      ∀ {q : ℕ}, q ≤ ⌊(N : ℝ)^δ⌋₊ →
      ∃ arch : InfinitePlace F → FullGrid (Fin n) N → Prop,
        (∀ l x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ arch l (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        ∀ l x, arch l x → rowHeight C Q.1 pureLabel x l.embedding ≤ (N : ℝ)^height := by
  obtain ⟨ε,height,hε,arch⟩ := letterGoodArchPower C R.1 params hc bost f i hi hC hn
  obtain ⟨δ,hδ,hδ',rate⟩ := simultaneous_arch_rate hε n
  refine ⟨δ,height,hδ,hδ',?_⟩
  filter_upwards [arch,rate] with N ha hr
  intro inst F fF nf alg Q hQ label pureLabel hpure G addG expE ker embed hl q hq
  refine ha Q.1 pureLabel (congrArg Prod.fst hQ) ?_ ((Nat.mul_le_mul_right _ hq).trans hr)
  intro a b hab
  have h (x : Fin n → ZMod N) : embed (pureLabel x) = periodValue expE N x := by
    have h' := hl (Sum.elim x 0)
    rw [hpure] at h'
    exact h'
  apply periodMap_injective expE ker N
  exact (h a).symm.trans ((congrArg embed hab).trans (h b))

#print axioms towerArchPower
end Q484.Mixed
