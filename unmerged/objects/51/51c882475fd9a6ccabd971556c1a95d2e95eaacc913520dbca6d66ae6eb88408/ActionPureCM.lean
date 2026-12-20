import Q484.HeightFull.FiniteKummerEnd
import Q484.Height.CMIndependence

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open WeierstrassCurve.Affine Q484.Geometry

variable {I K L : Type} [Fintype I] [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)

local notation "El" => Point (W.baseChange L)

/-- The marked points are fixed by the involution, even when the CM
endomorphism is only defined after extending their field of definition. -/
theorem markedEndIndependent_of_CM (P : I → W.Point)
    (ind : LinearIndependent ℤ P)
    (B : AbelianVariety K) (b : B.pointsOver L ≃+ El)
    (x : I → B.pointsOver L)
    (base : ∀ i, b (x i) = weierstrassBasePoint W L (P i))
    (θ conjugation : El →+ El) (t d : ℤ) (disc : t^2 - 4*d ≠ 0)
    (norm : ∀ y, θ (θ y) = t • θ y - d • y)
    (fixed : ∀ i, conjugation (b (x i)) = b (x i))
    (conj : ∀ y, conjugation (θ y) = t • conjugation y - θ (conjugation y))
    (cm : ∀ (f : B.pointsOver L →+ B.pointsOver L) (u : B.variety ⟶ B.variety),
      (∀ y, (f y).toMul = y.toMul ≫ u) →
      ∃ a c : ℤ, ∀ y, b (f y) = a • b y + c • θ (b y)) :
    markedEndIndependent B x := by
  intro F hF hsum
  choose u hu using hF
  choose a c hac using fun i => cm (F i) (u i) (hu i)
  have inj : Function.Injective (weierstrassBasePoint W L) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro y hy
    cases y with
    | zero => rfl
    | some x y hxy => cases hy
  have independent : ∀ (r : I → ℤ) (m : ℤ), m ≠ 0 →
      m • (∑ i, r i • b (x i)) = 0 → r = 0 := by
    intro r m hm h
    have he : (∑ i, (m * r i) • P i) = 0 := by
      apply inj
      simp only [base,Finset.smul_sum] at h
      simpa only [map_zero,map_sum,map_zsmul,mul_smul] using h
    funext i
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp ind (fun i => m * r i) he i)).resolve_left hm
  let θbar : El →+ El := t • AddMonoidHom.id _ - θ
  have htrace : ∀ y, θbar y = t • y - θ y := fun _ => rfl
  have hrel := congrArg b hsum
  simp only [map_sum,hac,map_zero] at hrel
  obtain ⟨ha,hc⟩ := cm_independent_mod_torsion (fun i => b (x i)) independent
    θ θbar conjugation _ disc (cm_discriminant θ θbar t d htrace norm) fixed
    (fun i => by rw [conj,fixed,htrace]) a c 1 one_ne_zero (by rw [one_smul]; exact hrel)
  intro i
  apply AddMonoidHom.ext
  intro y
  apply b.injective
  rw [hac,ha,hc]
  simp

#print axioms markedEndIndependent_of_CM
end Q484.Height
