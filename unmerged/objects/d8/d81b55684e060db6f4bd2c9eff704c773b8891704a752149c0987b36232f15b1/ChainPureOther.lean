import Q484.SingleCrystal.ChainPurePullLoci
import Q484.SingleCrystal.ChainFamilyOther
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

include he hU in
theorem curvePureOtherShiftData [Fintype I] {L : Type} [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    {M : Type} [Fintype M] [DecidableEq M] (R : Unit → E.points) (hn : Nonempty (e ⁻¹ᵁ U K i))
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    (hggk : GGKComparison (K := K) A) :
    ∃ (B : ℕ) (H G : ℝ), 0 ≤ H ∧ 0 ≤ G ∧
    ∀ {F P : Type} [Field F] [NumberField F] [Algebra K F] [Fintype P] [DecidableEq P]
      {N d : ℕ} [NeZero N] {J : Type}
    (h : Fin d ≃ Col M J)
    (σ : F →ₐ[K] L) (Q : Unit → fieldRows E.total F)
    (label : (Fin 2 → ZMod N) →+ fieldRows E.total F),
    Function.Injective label → (∀ a, N • Q a = restrictPoints E.total (fieldPointArrow K F) (R a)) →
    ∀ (recv : Finset (FinitePlace F)),
    ∃ loci : ∀ S : Finset P, CurveBoxBlock M → Finset (↥S → Fin 2 → ZMod N),
      (∀ S : Finset P, S.card = 2 → ∀ b, (loci S b).card ≤ B*N^2) ∧
      let incidence := (powersetCard 2 (univ : Finset P)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S)))
      ∃ good : (P → CurveBoxBlock M → Fin 2 → ZMod N) → FinitePlace F → (Fin d → ZMod N) → Prop,
        (∀ f ∉ incidence, ∀ v ∉ recv, ∀ x, (univ.filter fun t =>
          ¬good f v (x + curveSampleEmbed h (f t))).card ≤ Fintype.card Unit * 3) ∧
        ∀ f ∉ incidence, ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
          (∀ q, coefficientCost q weight (fun _ => 0) ≤
            Fintype.card Unit * (H*(1+Real.log N) + 3*((Fintype.card P).choose 2:ℝ)*G)) ∧
          ∀ v ∉ recv, ∀ y, good f v y → ∀ a (hy : chartKeep C (Q a) label (curvePureSource h a y)) j t,
            v (sectionValue C.U (C.coord t) (gridBlock (Q a) label (curvePureSource h a y) j).toMul.left (hy j)) ≤
              Real.exp (weight v) := by
  obtain ⟨D,j,hc,cut,_⟩ := projectiveDivisor A e i hn
  letI : IsClosedImmersion j.left := hc.1
  obtain ⟨B,hB⟩ := otherShiftCount count E j hc 1 (by decide) hdim
  choose H G hH hG grid using fun a : Unit => otherShiftGrid E e he i C hU (R a) j 1 hggk
    (fun k l => shiftCertificate (A := A) e i j k l he cut)
  refine ⟨6*B+1,∑ a, H a,∑ a, G a,sum_nonneg (fun a _ => hH a),sum_nonneg (fun a _ => hG a),?_⟩
  intro F P _ _ _ _ _ N d _ J h σ Q label hinj hQ recv
  let loci := relativeSchemeLoci (Lab := P) (fieldSpecMap K F) j
    (fun (_ : Option (Fin 2)) z => (E.project _ (label z)).toMul) 1
  refine ⟨curvePurePullLoci loci,curvePurePullLoci_size loci (hB σ label hinj),?_⟩
  intro incidence
  let cost := (∑ a, H a)*(1+Real.log N) + 3*((Fintype.card P).choose 2:ℝ)*(∑ a, G a)
  choose good bad weight using fun a : Unit => otherAcceptance C (Q a) label recv 1
    ((powersetCard 2 (univ : Finset P)).biUnion (fun S => incidenceSamples S (productLoci (loci S))))
    (H a*(1+Real.log N)) (G a) (H a*(1+Real.log N) + 3*((Fintype.card P).choose 2:ℝ)*G a + Real.log N)
    (by simp) (grid a (P:=P) (Q a) label (hQ a) recv)
  refine ⟨fun f v y => ∀ a, good a (curvePureProjection (I := M) a ∘ f) v (curvePureSource h a y),?_,?_⟩
  · intro f hf v hv x
    refine le_trans (card_le_card ?_) (curveFamilyBad (c := 3) (fun (a : Unit) (t : P) => good a (curvePureProjection (I := M) a ∘ f) v
      (curvePureSource h a (x + curveSampleEmbed h (f t)))) ?_)
    · intro t ht
      simp only [mem_filter] at ht ⊢
      exact ht
    intro a
    obtain ⟨ha,hfi⟩ := curvePurePullAvoid loci a f hf
    simp_rw [curvePureProjection_add]
    simpa using bad a _ ha hfi v hv (curvePureSource h a x)
  · intro f hf
    choose w hw hcost hval using fun a : Unit => weight a (curvePureProjection (I := M) a ∘ f)
      (curvePurePullAvoid loci a f hf).1 (curvePurePullAvoid loci a f hf).2
    refine ⟨fun v => ∑ a, w a v,fun v => sum_nonneg (fun a _ => hw a v),?_,?_⟩
    · intro q
      have heach (a : Unit) : (∑ v ∈ q, w a v / finrank ℚ F) ≤ cost := by
        have leH : H a ≤ ∑ b, H b := single_le_sum (f:=H) (fun b _ => hH b) (mem_univ a)
        have leG : G a ≤ ∑ b, G b := single_le_sum (f:=G) (fun b _ => hG b) (mem_univ a)
        have pos : 1 ≤ (N:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ N)
        have ln := Real.log_nonneg pos
        have hh := hcost a q
        simp only [coefficientCost,mul_zero,sum_const_zero,add_zero,add_sub_cancel_right] at hh
        exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right leH (by positivity))
          (mul_le_mul_of_nonneg_left leG (by positivity)))
      simp only [coefficientCost,mul_zero,sum_const_zero,add_zero,sum_div]
      rw [sum_comm]
      exact (sum_le_sum (fun a _ => heach a)).trans (by simp [cost,mul_add])
    · intro v hv y hy a hx j t
      exact (hval a v hv _ (hy a) hx j t).trans (Real.exp_le_exp.mpr
        (single_le_sum (f := fun b => w b v) (fun b _ => hw b v) (mem_univ a)))

#print axioms curvePureOtherShiftData
end Q484.JointCrystal



