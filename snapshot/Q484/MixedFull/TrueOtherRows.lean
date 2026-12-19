import Q484.PositiveSection.ZeroOtherShiftData
open Q484.Projection
open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open Q484.Division Finset Module
open scoped CategoryTheory.MonObj Fin.CommRing Classical

namespace Q484.Mixed
open Q484.PositiveSection
open Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include he hU in
theorem trueOtherRows [Fintype I] {L : Type} [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    (R : E.points) (hn : Nonempty (e ⁻¹ᵁ U K i))
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hggk : GGKComparison (K := K) A) :
    ∃ (B : ℕ) (H G : ℝ), 0 ≤ H ∧ 0 ≤ G ∧
    ∀ {F P : Type} [Field F] [NumberField F] [Algebra K F] [Fintype P] [DecidableEq P]
      {n N : ℕ} [NeZero N] (σ : F →ₐ[K] L) (Q : fieldRows E.total F)
      (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      Function.Injective label → N • Q = restrictPoints E.total (fieldPointArrow K F) R →
    ∀ (recv : Finset (FinitePlace F)),
      ∃ loci : ∀ S : Finset P, Option (Fin n) → Finset (↥S → Fin n → ZMod N),
      (∀ S : Finset P, S.card = g+1 → ∀ a,
        (loci S a).card ≤ B * N ^ (2 * (g + (g+1)*(g-1)))) ∧
      let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S)))
      ∀ Hf : ℝ, H * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
        ((Fintype.card P).choose (g+1) : ℝ) * G ≤ Hf →
    ∃ other : (P → Option (Fin n) → Fin n → ZMod N) → Bool → FinitePlace F → FullGrid (Fin n) N → Prop,
      (∀ f ∉ incidence, Function.Injective f → ∀ s v, v ∉ recv → ∀ x,
        (univ.filter fun i => ¬ other f s v (x + gridTorsionEmbed (Fin n) N (f i))).card ≤
          Fintype.card (Option (Fin n)) * g) ∧
      ∀ f ∉ incidence, Function.Injective f → ∀ s : Bool,
        ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
          (∀ q, coefficientCost q weight (fun _ => 0) ≤ Hf) ∧
          ∀ v ∉ recv, ∀ y, other f s v y → ∀ (h : chartKeep C (if s then 0 else Q) label y) j t,
            v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left (h j)) ≤
              Real.exp (weight v) := by
  obtain ⟨B,H,G,hH,hG,data⟩ := zeroOtherShiftData E e he i C hU count R hn g hg hdim hggk
  refine ⟨B,H,G,hH,hG,?_⟩
  intro F P _ _ _ _ _ n N _ σ Q label hi hQ recv
  obtain ⟨loci,hbad,cert⟩ := data (P := P) σ Q label hi hQ recv
  refine ⟨loci,hbad,?_⟩
  intro incidence Hf budget
  obtain ⟨good,hother,hfin⟩ := cert (Hf + Real.log N) (by rwa [add_sub_cancel_right])
  let π := fun (s : Bool) (y : FullGrid (Fin n) N) => if s then (0,y.2) else y
  refine ⟨fun f s v y => good f v (π s y),?_,?_⟩
  · intro f hf hinj s v hv x
    cases s
    · exact hother f hf hinj v hv x
    · have eq (a : Option (Fin n) → Fin n → ZMod N) :
          π true (x + gridTorsionEmbed (Fin n) N a) =
            (0,x.2) + gridTorsionEmbed (Fin n) N a := by
        apply Prod.ext
        · change (0 : Fin N) = 0 + 0
          rw [zero_add]
        · rfl
      simp only [eq]
      exact hother f hf hinj v hv (0,x.2)
  · intro f hf hinj s
    obtain ⟨w,hw,hcost,hval⟩ := hfin f hf hinj
    rw [add_sub_cancel_right] at hcost
    refine ⟨w,hw,hcost,?_⟩
    intro v hv y hy
    have heq : gridBlock Q label (π s y) = gridBlock (if s then 0 else Q) label y := by
      funext j
      cases s <;> cases j <;> simp [π,gridBlock]
    have hh := hval v hv (π s y) hy
    unfold chartKeep at hh ⊢
    rw [heq] at hh
    exact hh

#print axioms trueOtherRows
end Q484.Mixed
