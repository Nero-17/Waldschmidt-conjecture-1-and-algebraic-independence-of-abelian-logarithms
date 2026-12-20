import Q484.JointCrystal.CurveBoxAtStage
import Q484.FourierCut.ActualChart

namespace Q484.CrystalFull
open Q484.FourierCut Q484.JointCrystal Q484.Crystal Q484.Height Matrix
open scoped Classical
set_option maxHeartbeats 2800000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

theorem joint_scalar_direction (w : Fin d → ℂ) :
    (∑ j, w j • symbolDirections (curveBoxBasis h U B m c) j) (h.symm .scalar) =
      U.det * w (h.symm .scalar) / (2 * Real.pi * Complex.I) := by
  let P := periodMatrix U * jetMatrix B m c
  have he : (∑ j, P .scalar (h j) * w j) = U.det * w (h.symm .scalar) := by
    have ht : (P *ᵥ (w ∘ h.symm)) .scalar = U.det * w (h.symm .scalar) := by
      unfold P periodMatrix jetMatrix
      rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
      rfl
    rw [← ht]
    simp only [Matrix.mulVec, dotProduct]
    simpa using Equiv.sum_comp h (fun j => P .scalar j * w (h.symm j))
  rw [← he,Finset.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul, symbolDirections,curveBoxBasis,
    transpose_apply,submatrix_apply,Equiv.apply_symm_apply,P]
  ring

theorem joint_scalar_chart (hU : U.det = 2 * Real.pi * Complex.I)
    (x : Fin d → ℂ) (r : ℝ) (w : Fin d → ℂ) :
    (x + ∑ j, ((r : ℂ) * w j) • symbolDirections (curveBoxBasis h U B m c) j)
      (h.symm .scalar) = x (h.symm .scalar) + (r : ℂ) * w (h.symm .scalar) := by
  rw [Pi.add_apply, joint_scalar_direction h U B m c (fun j => (r : ℂ) * w j),hU]
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [mul_div_cancel_left₀ _ hn]

theorem joint_direction_radius (v : Fin d → Fin d → ℂ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : Fin d → ℂ, ‖t‖ < R → ‖∑ j, t j • v j‖ ≤ ρ := by
  let M : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun z => ∑ j, z j • v j
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  obtain ⟨R,hR,h⟩ := Metric.continuousAt_iff.mp
    (M.toContinuousLinearMap.continuous.continuousAt (x := 0)) ρ hr
  refine ⟨R,hR,fun t ht => ?_⟩
  have he : ‖M t‖ < ρ := by simpa using h (show dist t 0 < R by simpa using ht)
  exact he.le

end Q484.CrystalFull

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.CrystalFull
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.FourierCut
set_option maxHeartbeats 2600000

theorem joint_chart_balls {K σ T : Type} [Field K] [Algebra K ℂ] [Fintype σ] [Fintype T]
    {A : AbelianVariety K} {E : VectorExtension A} {n d : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : T → RegularChart E.total base σ)
    (b : T → fieldRows E.total ℂ)
    (M : T → (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)) (i : Fin d)
    {Ω : Set (Fin d → ℝ)} {margin : ℝ} (hΩ : Bornology.IsBounded Ω) (hmargin : 0 < margin)
    (hm : ∀ j, ∀ x ∈ Ω, (b j + exp (t.symm (M j (fun l => (x l : ℂ))))).toMul.left
      (⊥ : PrimeSpectrum ℂ) ∈ (C j).U) :
    ∃ ρ W : ℝ, 0 < ρ ∧ ρ ≤ margin ∧ 1 ≤ W ∧
      generatorBalls (fun y => Sum.elim (fun _ : Unit => y i)
        (fun p : T × σ => chartCoordinates (E := E) exp t (C p.1) (b p.1) (M p.1) y p.2))
        Ω margin ρ W := by
  obtain ⟨r,w,hr,hw,hs⟩ := family_generatorBalls
    (fun j => chartCoordinates (E := E) exp t (C j) (b j) (M j))
    (fun j => coordinateBall hexp t (C j) (b j) (M j) hΩ hmargin (hm j))
  obtain ⟨s,a,hs₀,ha,hp⟩ := uniformCoordinateBall hΩ hmargin
    (fun y (_ : Unit) => y i)
    (fun x _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _)
  refine ⟨min (min r s) margin,max w a,lt_min (lt_min hr hs₀) hmargin,
    min_le_right _ _,hw.trans (le_max_left _ _),?_⟩
  intro x hx
  have h1 : min (min r s) margin ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min r s) margin ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  constructor
  · rintro (u | p) y hy
    · exact (hp x hx).1 u y (Metric.closedBall_subset_closedBall h2 hy)
    · exact (hs x hx).1 p y (Metric.closedBall_subset_closedBall h1 hy)
  · rintro y hy (u | p)
    · exact ((hp x hx).2 y (Metric.closedBall_subset_closedBall h2 hy) u).trans (le_max_right _ _)
    · exact ((hs x hx).2 y (Metric.closedBall_subset_closedBall h1 hy) p).trans (le_max_left _ _)

end Q484.CrystalFull
