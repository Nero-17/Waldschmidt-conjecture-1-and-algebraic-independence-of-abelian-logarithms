import Mathlib

namespace Q484.Height.VectorPoleReduce
open Filter Topology MvPolynomial
noncomputable section
set_option maxHeartbeats 900000
private theorem leading (x y X Y : ℂ → ℂ)
    (hx : AnalyticAt ℂ X 0) (hy : AnalyticAt ℂ Y 0)
    (x₀ : X 0 = 1) (y₀ : Y 0 = -2)
    (ex : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^2*x z = X z)
    (ey : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^3*y z = Y z) (n : ℕ) :
    ∃ (p : MvPolynomial (Fin 2) ℂ) (H : ℂ → ℂ), AnalyticAt ℂ H 0 ∧ H 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), z^(n+2)*MvPolynomial.eval ![x z,y z] p = H z := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨MvPolynomial.X 0,X,hx,by simp [x₀],?_⟩
    simpa using ex
  | one =>
    refine ⟨MvPolynomial.X 1,Y,hy,by simp [y₀],?_⟩
    simpa using ey
  | more n ih _ =>
    obtain ⟨p,H,hH,h₀,he⟩ := ih
    refine ⟨p * MvPolynomial.X 0,fun z => H z * X z,hH.mul hx,mul_ne_zero h₀ (by simp [x₀]),?_⟩
    filter_upwards [he,ex] with z hz h
    rw [map_mul,eval_X,← hz,← h,pow_add z (n+2) 2]
    change _ * (_ * x z) = _
    ring

theorem reduce (x y f X Y F : ℂ → ℂ) (n : ℕ)
    (hx : AnalyticAt ℂ X 0) (hy : AnalyticAt ℂ Y 0) (hf : AnalyticAt ℂ F 0)
    (x₀ : X 0 = 1) (y₀ : Y 0 = -2)
    (ex : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^2*x z = X z)
    (ey : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^3*y z = Y z)
    (ef : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^n*f z = F z) :
    ∃ (p : MvPolynomial (Fin 2) ℂ) (c : ℂ) (g : ℂ → ℂ),
      AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), f z - MvPolynomial.eval ![x z,y z] p - c/z = g z := by
  induction n generalizing f F with
  | zero =>
    refine ⟨0,0,F,hf,?_⟩
    simpa using ef
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨0,F 0,dslope F 0,hf.dslope 0,?_⟩
      filter_upwards [ef,self_mem_nhdsWithin] with z h hz
      change z ≠ 0 at hz
      rw [map_zero,sub_zero,dslope_of_ne F hz,slope_def_field,sub_zero,← h,pow_one]
      field_simp
    | succ n =>
      obtain ⟨p,H,hH,h₀,he⟩ := leading x y X Y hx hy x₀ y₀ ex ey n
      let a := F 0 / H 0
      let G := fun z => F z - a * H z
      have hg : AnalyticAt ℂ G 0 := hf.sub (analyticAt_const.mul hH)
      have hg₀ : G 0 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ h₀).symm
      have step : ∀ᶠ z in 𝓝[≠] (0:ℂ),
          z^(n+1)*(f z - a * MvPolynomial.eval ![x z,y z] p) = dslope G 0 z := by
        filter_upwards [ef,he,self_mem_nhdsWithin] with z h hp hz
        change z ≠ 0 at hz
        rw [dslope_of_ne G hz,slope_def_field,hg₀,sub_zero,sub_zero,eq_div_iff hz]
        unfold G
        rw [← h,← hp,pow_succ z (n+1)]
        ring
      obtain ⟨q,c,g,hg',eq⟩ := ih _ _ (hg.dslope 0) step
      refine ⟨C a * p + q,c,g,hg',?_⟩
      filter_upwards [eq] with z h
      rw [map_add,map_mul,eval_C,← h]
      ring

#print axioms reduce
end
end Q484.Height.VectorPoleReduce
