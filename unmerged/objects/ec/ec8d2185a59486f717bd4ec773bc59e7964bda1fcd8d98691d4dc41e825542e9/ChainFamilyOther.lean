import Q484.SingleCrystal.ChainPullLoci
import Q484.Local.OtherAcceptance
import Q484.Local.OtherShiftData

open Q484.Projection
open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open Q484.Division Finset Module
open scoped CategoryTheory.MonObj Fin.CommRing Classical

namespace Q484.JointCrystal
open Q484.Local Q484.Crystal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

theorem curveFamilyBad {M P : Type} [Fintype M] [Fintype P] (test : M → P → Prop)
    {c : ℕ} (h : ∀ a, (univ.filter fun t => ¬test a t).card ≤ c) :
    (univ.filter fun t => ¬∀ a, test a t).card ≤ Fintype.card M * c := by
  let failures := fun a => univ.filter fun t => ¬test a t
  have sub : (univ.filter fun t => ¬∀ a, test a t) ⊆ univ.biUnion failures := by
    intro t ht
    obtain ⟨a,ha⟩ := not_forall.mp (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (fun a _ => h a)).trans (by simp)))

include he hU in
theorem curveFamilyOtherShiftData [Fintype I] {L : Type} [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    (R : E.points) (hn : Nonempty (e ⁻¹ᵁ U K i))
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    (hggk : GGKComparison (K := K) A) :
    ∃ (B : ℕ) (H G : ℝ), 0 ≤ H ∧ 0 ≤ G ∧
    ∀ {F P : Type} [Field F] [NumberField F] [Algebra K F] [Fintype P] [DecidableEq P]
      {N d : ℕ} [NeZero N] {M J : Type} [Fintype M] [DecidableEq M]
    (h : Fin d ≃ Col M J)
    (σ : F →ₐ[K] L) (Q : fieldRows E.total F)
    (label : (Fin 2 → ZMod N) →+ fieldRows E.total F),
    Function.Injective label → N • Q = restrictPoints E.total (fieldPointArrow K F) R →
    ∀ (recv : Finset (FinitePlace F)),
    ∃ loci : ∀ S : Finset P, CurveBoxBlock M → Finset (↥S → Fin 2 → ZMod N),
      (∀ S : Finset P, S.card = 2 → ∀ b, (loci S b).card ≤ B*N^2) ∧
      let incidence := (powersetCard 2 (univ : Finset P)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S)))
      ∃ good : (P → CurveBoxBlock M → Fin 2 → ZMod N) → FinitePlace F → (Fin d → ZMod N) → Prop,
        (∀ f ∉ incidence, ∀ v ∉ recv, ∀ x, (univ.filter fun t =>
          ¬good f v (x + curveSampleEmbed h (f t))).card ≤ Fintype.card M * 3) ∧
        ∀ f ∉ incidence, ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
          (∀ q, coefficientCost q weight (fun _ => 0) ≤
            Fintype.card M * (H*(1+Real.log N) + 3*((Fintype.card P).choose 2:ℝ)*G)) ∧
          ∀ v ∉ recv, ∀ y, good f v y → ∀ a (hy : chartKeep C Q label (curveMarkedSource h a y)) j t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label (curveMarkedSource h a y) j).toMul.left (hy j)) ≤
              Real.exp (weight v) := by
  obtain ⟨B,H,G,hH,hG,run⟩ := otherShiftData E e he i C hU count R hn 1 (by decide) hdim hggk
  refine ⟨6*B+1,H,G,hH,hG,?_⟩
  intro F P _ _ _ _ _ N d _ M J _ _ h σ Q label hinj hQ recv
  obtain ⟨loci,hloci,cert⟩ := run (P := P) σ Q label hinj hQ recv
  refine ⟨curvePullLoci loci,curvePullLoci_size loci hloci,?_⟩
  intro incidence
  let cost := H*(1+Real.log N) + 3*((Fintype.card P).choose 2:ℝ)*G
  obtain ⟨good,bad,weight⟩ := otherAcceptance C Q label recv 1
    ((powersetCard 2 (univ : Finset P)).biUnion (fun S => incidenceSamples S (productLoci (loci S))))
    (H*(1+Real.log N)) G (cost+Real.log N) (by simp [cost]) cert
  refine ⟨fun f v y => ∀ a, good (curveProjection a ∘ f) v (curveMarkedSource h a y),?_,?_⟩
  · intro f hf v hv x
    refine le_trans (card_le_card ?_) (curveFamilyBad (c := 3) (fun (a : M) (t : P) => good (curveProjection a ∘ f) v
      (curveMarkedSource h a (x + curveSampleEmbed h (f t)))) ?_)
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
    intro a
    obtain ⟨ha,hfi⟩ := curvePullAvoid loci a f hf
    simp_rw [curveProjection_add]
    simpa using bad _ ha hfi v hv (curveMarkedSource h a x)
  · intro f hf
    choose w hw hcost hval using fun a : M => weight (curveProjection a ∘ f)
      (curvePullAvoid loci a f hf).1 (curvePullAvoid loci a f hf).2
    refine ⟨fun v => ∑ a, w a v,fun v => sum_nonneg (fun a _ => hw a v),?_,?_⟩
    · intro q
      have heach (a : M) : (∑ v ∈ q, w a v / finrank ℚ F) ≤ cost := by
        simpa [coefficientCost] using hcost a q
      simp only [coefficientCost,mul_zero,sum_const_zero,add_zero,sum_div]
      rw [sum_comm]
      exact (sum_le_sum (fun a _ => heach a)).trans (by simp [cost])
    · intro v hv y hy a hx j t
      exact (hval a v hv _ (hy a) hx j t).trans (Real.exp_le_exp.mpr
        (single_le_sum (f := fun b => w b v) (fun b _ => hw b v) (mem_univ a)))

#print axioms curveFamilyOtherShiftData
end Q484.JointCrystal
