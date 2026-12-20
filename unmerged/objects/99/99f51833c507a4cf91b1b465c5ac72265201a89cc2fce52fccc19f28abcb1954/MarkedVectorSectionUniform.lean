import Q484.HeightFull.MarkedVectorSection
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
theorem markedVectorSectionUniform (A₀ : Fin 5 → K) (hcurve : VectorAffineModel e A₀)     (q : ℕ) [Fact q.Prime] (c : K) (C₀ : ℝ) (hC : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      {J : I → Type} (a : Values (F := F) J) (Y : I → E.ambientPoints F)
      (n j : ℕ), 0 < n → j ≤ n → ¬ q ∣ n →
      (∀ t, n • Y t = j • restrictPoints E.total (fieldPointArrow K F) (R t)) →
      ∀ (hy : ∀ t, (E.project _ (Y t)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
      (∀ t, a.B t = vectorAt E (Y t) (sectionValueAt E e s 2 (E.project _ (Y t)) (hy t)) k / algebraMap K F c) →
      ∀ {Cp : Type} [NormedField Cp] [NormedAlgebra ℚ_[q] Cp]
        (σ : F →+* Cp) (v : FinitePlace F) (u : ℝ), 0 < u → (∀ z, v z ^ u = ‖σ z‖) →
        C₀ ≤ ‖σ (algebraMap K F c)‖ →
        (∀ t, ‖σ (pivotRatios e 2 (E.project _ (Y t)) (hy t) 0)‖ ≤ (q:ℝ)^12) →
        ∀ t, ‖σ (a.B t)‖ ≤ B := by
  obtain ⟨M,d,_,P,_,_,_,_,_,_,_,_,loc⟩ :=
    markedVectorSection E e he s hs k R A₀ hcurve (D:=0) le_rfl
  let L := fun b : ℕ => Real.log (‖(b:ℚ_[q])‖⁻¹)
  let r := Real.log ((q:ℝ)^12)
  let b := fun t => Real.exp (L (M t) + d t * (3*r + 2*L P + (L (M t) + 0)))
  have hb : ∀ t, 0 < b t := fun _ => Real.exp_pos _
  refine ⟨(1 + ∑ t, b t) / C₀, div_pos (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun t _ => (hb t).le)) hC,?_⟩
  intro F _ _ _ J a Y n j hn hj cop hY hy ha Cp _ _ σ v u hu hv hc hx t
  let a' : Values (F:=F) J := { a with B := fun i => vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) (hy i)) k }
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have hpow : (1:ℝ) ≤ (q:ℝ)^12 := one_le_pow₀ hq
  have bound (i : I) : v (pivotRatios e 2 (E.project _ (Y i)) (hy i) 0) ≤ Real.exp (r/u) := by
    apply (Real.rpow_le_rpow_iff (NonnegHomClass.apply_nonneg v _) (Real.exp_pos _).le hu).mp
    rw [hv,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,div_mul_cancel₀ _ hu.ne',
      show Real.exp r = (q:ℝ)^12 from Real.exp_log (zero_lt_one.trans_le hpow)]
    exact hx i
  have h := ((loc F a' Y n j hn hj hY hy (fun _ => rfl)).2.2 v (r/u)
    (div_nonneg (Real.log_nonneg hpow) hu.le) bound).2 q σ u hu.le hv t
  have hunit : ‖(n:ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr cop)
  rw [div_mul_cancel₀ _ hu.ne'] at h
  change ‖σ (a'.B t)‖ ≤ Real.exp (L (M t) + d t * (3*r + 2*L P + (L (M t) + L n))) at h
  rw [show L n = 0 by simp [L,hunit]] at h
  rw [ha,map_div₀,norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) hC hc).trans (div_le_div_of_nonneg_right ?_ hC.le); exact h.trans ((Finset.single_le_sum (f:=b) (fun i _ => (hb i).le)
    (Finset.mem_univ t)).trans (le_add_of_nonneg_left zero_le_one))

#print axioms markedVectorSectionUniform
end Q484.HeightFull



