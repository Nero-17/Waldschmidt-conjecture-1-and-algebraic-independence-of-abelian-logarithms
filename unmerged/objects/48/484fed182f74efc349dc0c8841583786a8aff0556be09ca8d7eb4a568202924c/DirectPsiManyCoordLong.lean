import Q484.HeightFull.ChosenSignedPointPeriod
import Q484.HeightFull.ChosenSignedPointModel

import Q484.SignedFull.DirectPsiManyCoord
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.HeightFull Q484.Geometry
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open scoped Classical PeriodPair CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

theorem signed_point_long_bounds
    (input : ∀ σ : K →+* ℂ, ∃ L, SignedPointPeriod (W.map σ) L)
    (h1 : IsIntegral ℤ W.a₁) (h2 : IsIntegral ℤ W.a₂) (h3 : IsIntegral ℤ W.a₃)
    (h4 : IsIntegral ℤ W.a₄) (h6 : IsIntegral ℤ W.a₆) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [DecidableEq F] (k : Type) [Field k] [DecidableEq k] (D : WeierstrassCurve k)
      (N : ℕ) (_ : 0 < N) (_ : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2),
      let E := W.baseChange F
      ∀ e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point,
      ∃ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b ∧
      ∀ (T : D.toAffine.Point), N • T = 0 → T ≠ 0 →
        let x := affineCoords E.toAffine (jetLabelPoint e T) false
        let y := affineCoords E.toAffine (jetLabelPoint e T) true
        ∀ i : Fin 3, IsIntegral ℤ (((12*N^4:ℕ):F) * ![x+E.b₂/12,2*y+E.a₁*x+E.a₃,b T] i) ∧
          ∀ j : F →+* ℂ, ‖j (![x+E.b₂/12,2*y+E.a₁*x+E.a₃,b T] i)‖ ≤ 2*(C*N)^3 := by
  choose L hl using input
  letI := Fintype.ofFinite (K →+* ℂ)
  obtain ⟨C,hc,bd⟩ := signed_finite_period_bounds (Finset.univ.image L)
  refine ⟨C,hc,?_⟩
  intro F _ _ _ _ k _ _ D N pos card E e
  let j₀ : F →+* ℂ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace F))).embedding
  obtain ⟨π,ker,coord,surj⟩ := hl (j₀.comp (algebraMap K F))
  obtain ⟨b,law⟩ := jetModelSlope_periodPair D E e pos card j₀ _ π ker coord surj
  refine ⟨b,law,?_⟩
  intro T ht nt x y i
  refine ⟨signed_point_integral_model D E e pos card b law
    (IsIntegral.map (algebraMap K F).toIntAlgHom h1)
    (IsIntegral.map (algebraMap K F).toIntAlgHom h2)
    (IsIntegral.map (algebraMap K F).toIntAlgHom h3)
    (IsIntegral.map (algebraMap K F).toIntAlgHom h4)
    (IsIntegral.map (algebraMap K F).toIntAlgHom h6) T ht nt i,?_⟩
  intro j
  let σ := j.comp (algebraMap K F)
  obtain ⟨π',ker',coord',surj'⟩ := hl σ
  exact signed_point_arch_fin D E e pos card j (L σ) π' ker' coord' surj' b law hc
    (bd _ (Finset.mem_image_of_mem L (Finset.mem_univ σ))) T ht nt i

#print axioms signed_point_long_bounds
end Q484.Height

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightFull Q484.Height Q484.Scales Filter
open scoped Classical PeriodPair
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
variable {I K : Type} [Finite I] [Field K] [NumberField K] (W : I → WeierstrassCurve K)
theorem psiManyCoord_long_bounds
    (input : ∀ i (σ : K →+* ℂ), ∃ L, SignedPointPeriod ((W i).map σ) L)
    (h1 : ∀ i, IsIntegral ℤ (W i).a₁) (h2 : ∀ i, IsIntegral ℤ (W i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (W i).a₃) (h4 : ∀ i, IsIntegral ℤ (W i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (W i).a₆) (r s : ℕ) :
    ∀ᶠ m : ℕ in atTop, let N := m^(2*r)
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      (k : Type) [Field k] [DecidableEq k] (D : I → WeierstrassCurve k)
      (_ : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2),
      let E := fun i => (W i).baseChange F
      ∀ e : ∀ i, killedBy N (E i).toAffine.Point ≃+ killedBy N (D i).toAffine.Point,
      ∃ b : ∀ i, (D i).toAffine.Point → F,
        let coord := fun i => psiManyCoord (D i) (E i) (e i) (b i)
        (∀ i, JetModelSlopeLaw (D i) (E i) (e i) (b i)) ∧
        (∀ i P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P j)) ∧
        (∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ j, ‖σ (coord i P j)‖ ≤ Real.exp ((smoothR m)^2)) ∧
        0 ≤ (smoothR m)^2 ∧ (smoothR m)^2 ≤ (smoothR m)^(s+2) := by
  choose C hc bd using fun i => signed_point_long_bounds (W i) (input i) (h1 i) (h2 i) (h3 i) (h4 i) (h6 i)
  filter_upwards [eventually_all.mpr (fun i => psiManyCoord_price r (hc i)),
    eventually_gt_atTop 0, smooth_top.eventually (eventually_ge_atTop 1)] with m price hm hR
  intro N F _ _ _ _ k _ _ D card E e
  have hn : 0 < N := pow_pos hm _
  choose b law bound using fun i => bd i F k (D i) N hn (card i) (e i)
  have both (i : I) (T : (D i).toAffine.Point) (ht : N • T = 0) (j : Fin 3) :
      let v := psiManyCoord (D i) (E i) (e i) (b i) T j
      IsIntegral ℤ (((12*N^4:ℕ):F)*v) ∧ ∀ σ : F →+* ℂ, ‖σ v‖ ≤ Real.exp ((smoothR m)^2) := by
    by_cases hz : T = 0
    · simp [psiManyCoord,hz,isIntegral_zero,(Real.exp_pos _).le]
    have h := bound i T ht hz (j+2)
    have h' := And.intro h.1 (fun σ => (h.2 σ).trans (price i))
    have perm (x y z : F) : ![z,x,y] j = ![x,y,z] (j+2) := by fin_cases j <;> rfl
    simp only [psiManyCoord,if_neg hz,perm]
    exact h'
  exact ⟨b,law,fun i P ht j => (both i P ht j).1,
    fun σ i P ht j => (both i P ht j).2 σ,sq_nonneg _,
    pow_le_pow_right₀ hR (by omega)⟩

#print axioms psiManyCoord_long_bounds
end Q484.Signed.Direct


