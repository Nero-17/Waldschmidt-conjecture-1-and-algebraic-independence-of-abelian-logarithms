import Q484.HeightFull.MarkedVectorSectionUniform
import Q484.Division.ReceivePadic
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (k : Fin E.degree) (R : I → E.points)

include he hs in
theorem markedVectorSectioopen Q484.Division IsDedekindDomain

theorem markedReceivePower {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (q : ℕ) [hq : Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [hw : place.LiesOver (Ideal.span {(q : ℤ)})]
    (w : ↥(primesOverFinset place (𝓞 F))) :
    ∃ (v : FinitePlace F) (u : ℝ), 0 < u ∧
      ∀ z, v z ^ u = ‖algebraMap F (receiveField F q place w) z‖ := by
  let v := vPrime (NeZero.ne place) w
  have h : (q : 𝓞 F) ∈ v.asIdeal := placeAbove_mem (NeZero.ne place) w hw
  have ht := (FinitePlace.norm_lt_one_iff_mem F v (q : 𝓞 F)).mpr h
  rw [map_natCast] at ht
  refine ⟨FinitePlace.mk v,-Real.log q / Real.log (FinitePlace.mk v (q:F)),
    div_pos_of_neg_of_neg (neg_neg_of_pos (Real.log_pos (by exact_mod_cast hq.out.one_lt)))
      (Real.log_neg ((FinitePlace.mk v).val.pos (by exact_mod_cast hq.out.ne_zero)) ht),?_⟩
  intro z
  rw [norm_valuedCompletion]
  rfl
include he hs in
theorem markedVectorReceive (A₀ : Fin 5 → K) (hcurve : VectorAffineModel e A₀)     (q : ℕ) [Fact q.Prime] (c : K) (hc : c ≠ 0) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      {J : I → Type} (a : Values (F := F) J) (Y : I → E.ambientPoints F)
      (n j : ℕ), 0 < n → j ≤ n → ¬ q ∣ n →
      (∀ t, n • Y t = j • restrictPoints E.total (fieldPointArrow K F) (R t)) →
      ∀ (hy : ∀ t, (E.project _ (Y t)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
      (∀ t, a.B t = vectorAt E (Y t) (sectionValueAt E e s 2 (E.project _ (Y t)) (hy t)) k / algebraMap K F c) →
      ∀ {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
        (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
        (w : ↥(primesOverFinset place (𝓞 F))),
        let σ := algebraMap F (receiveField F q place w)
        (∀ t, ‖σ (pivotRatios e 2 (E.project _ (Y t)) (hy t) 0)‖ ≤ (q:ℝ)^12) →
        ∀ t, ‖σ (a.B t)‖ ≤ B := by
  obtain ⟨M,_,hM,_,cf⟩ := Q484.Height.vectorCoefficientsUniform (fun _ => c⁻¹)
  obtain ⟨B,hB,loc⟩ := markedVectorSectionUniform E e he s hs k R A₀ hcurve q c
    (Real.exp (Real.log (‖(M:ℚ_[q])‖⁻¹)))⁻¹ (inv_pos.mpr (Real.exp_pos _))
  refine ⟨B,hB,?_⟩
  intro F _ _ _ J a Y n j hn hj cop hY hy ha Base _ _ _ place _ _ w σ hx
  obtain ⟨v,u,hu,hv⟩ := markedReceivePower F q place w
  refine loc F a Y n j hn hj cop hY hy ha σ v u hu hv ?_ hx
  have h := Real.rpow_le_rpow (NonnegHomClass.apply_nonneg v _)
    ((cf F).2.2.2.1 v 0) hu.le
  rw [hv,map_inv₀,map_inv₀,norm_inv,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    Q484.Height.integerLog_receive q M hM v σ u hv] at h
  have hpos : 0 < ‖σ (algebraMap K F c)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr ((map_ne_zero (algebraMap K F)).mpr hc))
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hpos) h

#print axioms markedVectorReceive
end Q484.HeightFull
