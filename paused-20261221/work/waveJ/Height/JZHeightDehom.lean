import JYHeightActual

open AlgebraicGeometry MvPolynomial
open scoped Classical
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {ι : Type} (K : Type) [Field K] (i : ι)

theorem jzSectionOnto : Function.Surjective (jtSectionMap K i) := by
  intro z
  obtain ⟨p, hp⟩ := jyChartSurjective K i ((sectionEquiv K i).symm z)
  refine ⟨p, ?_⟩
  change sectionEquiv K i (jtChartMap K i p) = z
  rw [hp, RingEquiv.apply_symm_apply]

theorem jzSectionExt {R : Type} [CommRing R]
    (f g : Γ(space ι K, U K i) →+* R)
    (hc : ∀ c : K, f (jtSectionMap K i (C c)) = g (jtSectionMap K i (C c)))
    (hx : ∀ j : {j : ι // j ≠ i}, f (sectionEquiv K i (jtRatio K i j)) =
      g (sectionEquiv K i (jtRatio K i j))) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := jzSectionOnto K i z
  have he : f.comp (jtSectionMap K i) = g.comp (jtSectionMap K i) := by
    refine MvPolynomial.ringHom_ext hc ?_
    intro j
    have h : jtSectionMap K i (X j) = sectionEquiv K i (jtRatio K i j) := by
      change sectionEquiv K i (jtChartMap K i (X j)) = _
      rw [jtChartMap_X]
    rw [RingHom.comp_apply, RingHom.comp_apply, h, hx]
  exact DFunLike.congr_fun he p

noncomputable def jzSectionEval (x : ι → K) : Γ(space ι K, U K i) →+* K :=
  (jtPointMap K i x).comp (juSectionDehom K i)

theorem jzSectionEval_apply (x : ι → K)
    (p : MvPolynomial {j : ι // j ≠ i} K) :
    jzSectionEval K i x (jtSectionMap K i p) = jtPointMap K i x p := by
  change jtPointMap K i x (juDehom K i
    ((sectionEquiv K i).symm (sectionEquiv K i (jtChartMap K i p)))) = _
  rw [RingEquiv.symm_apply_apply, juRatioLeft K i p]

theorem jzSectionEval_ratio (x : ι → K) (j : {j : ι // j ≠ i}) :
    jzSectionEval K i x (sectionEquiv K i (jtRatio K i j)) = x j.val / x i := by
  have h : jtSectionMap K i (X j) = sectionEquiv K i (jtRatio K i j) := by
    change sectionEquiv K i (jtChartMap K i (X j)) = _
    rw [jtChartMap_X]
  rw [← h, jzSectionEval_apply]
  simp [jtPointMap]

theorem jzSectionEval_unique (x : ι → K) (f : Γ(space ι K, U K i) →+* K)
    (hc : ∀ c : K, f (jtSectionMap K i (C c)) = c)
    (hx : ∀ j : {j : ι // j ≠ i}, f (sectionEquiv K i (jtRatio K i j)) =
      x j.val / x i) : f = jzSectionEval K i x := by
  apply jzSectionExt K i
  · intro c
    rw [hc, jzSectionEval_apply]
    simp [jtPointMap]
  · intro j
    rw [hx, jzSectionEval_ratio]

theorem jzSection_cross (x : ι → K) (k : ι) (hi : x i ≠ 0) (hk : x k ≠ 0)
    (j : ι) (hji : j ≠ i) (hjk : j ≠ k) (hki : k ≠ i) :
    jzSectionEval K k x (sectionEquiv K k (jtRatio K k ⟨j,hjk⟩)) *
      jzSectionEval K i x (sectionEquiv K i (jtRatio K i ⟨k,hki⟩)) =
      jzSectionEval K i x (sectionEquiv K i (jtRatio K i ⟨j,hji⟩)) := by
  rw [jzSectionEval_ratio, jzSectionEval_ratio, jzSectionEval_ratio]
  change x j / x k * (x k / x i) = x j / x i
  field_simp

theorem jzSection_cancel (x : ι → K) (k : ι) (hi : x i ≠ 0) (hk : x k ≠ 0)
    (j : ι) (hji : j ≠ i) (hjk : j ≠ k) (hki : k ≠ i)
    (r : K) (hr : r * jzSectionEval K i x
      (sectionEquiv K i (jtRatio K i ⟨k,hki⟩)) =
      jzSectionEval K i x (sectionEquiv K i (jtRatio K i ⟨j,hji⟩))) :
    r = jzSectionEval K k x (sectionEquiv K k (jtRatio K k ⟨j,hjk⟩)) := by
  have hn : jzSectionEval K i x (sectionEquiv K i (jtRatio K i ⟨k,hki⟩)) ≠ 0 := by
    rw [jzSectionEval_ratio]
    exact div_ne_zero hk hi
  exact mul_right_cancel₀ hn (hr.trans (jzSection_cross K i x k hi hk j hji hjk hki).symm)

end Q484.Projection.ProjectiveChart
