import Q484.JointCrystal.ManyPairRawFamilyPriced
import Q484.JointCrystal.ManyPairRawScaleSmall
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Q484.Height.SigmaPeriods Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
variable {K F L k R : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] [Field k] [DecidableEq k] [CommRing R]
    {N : ℕ} [NeZero N]
variable {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)
open Q484.Scales Filter Q484.Smooth Q484.Mixed
theorem manyPairRawFamilyScale (h : Fin n ≃ Letter S) (A : Option S → Polynomial K) (t : K) (p : ℕ) [Fact p.Prime]
    {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ) (c : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let cap := (m:ℝ)*R^c
    let T := (m:ℝ)*R^(c+1)
    let field := fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h K l)
    ∀ {F L k Y U₀ : Type} [DecidableEq Y] [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [Algebra K L] [Field k] [DecidableEq k] {N : ℕ} [NeZero N]
    (M : Option S → ManyNodeVectorModel K)
    (W : Option S → WeierstrassCurve.Affine K) [∀ i, (W i).IsElliptic]
    (data : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c ((W i).c₄/12))
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (deg : ∀ i, (M i).E.degree = 1) (τ : F →ₐ[K] ℂ)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (σ : F →ₐ[K] L)
    (D : Option S → WeierstrassCurve k)
    (v : ∀ i, killedBy N ((W i).baseChange L).Point ≃+ killedBy N (D i).toAffine.Point)
    (card : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2)
    (B : ∀ i, (D i).toAffine.Point → L) (law : ∀ i, JetModelSlopeLaw (D i) ((W i).baseChange L) (v i) (B i))
    (q : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (P : Y → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (hq : ∀ i p, φ i (q i p).val = p.val)

    (hN : ¬ p ∣ N)
    (integral : ∀ i, let E := (W i).baseChange L
      ‖E.a₁‖ ≤ 1 ∧ ‖E.a₂‖ ≤ 1 ∧ ‖E.a₃‖ ≤ 1 ∧ ‖E.a₄‖ ≤ 1 ∧ ‖E.a₆‖ ≤ 1)
    (f : U₀ → MvPolynomial Vars K)
    (J d bits : ℕ) (im : K) (_him : im^2 = -1)
    (_hd : ∀ u, (f u).totalDegree ≤ d)
    (_hf : ∀ u m, ∃ x y : ℤ, (2:K)^bits * (f u).coeff m = (x:K)+(y:K)*im),
    (d:ℝ) ≤ cap → (bits:ℝ) ≤ cap → (J:ℝ) ≤ cap →
    let a := manyPairValues P (manyPairVectorFamily M (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) β q P)
    ∀ u x z, ‖σ (productJet J (fun y => jetAtPoint (denom Lab) field f (point (manyPairValid P y) (a y)) u) x z)‖ ≤ (2:ℝ)^T := by
  obtain ⟨e,G,hG,run⟩ := manyPairRawFamilyPriced h A t p
  have hp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let C := Real.log 2 + 2*Real.log p + (G+e*(2*Real.log p)+Real.log p)
  filter_upwards [(smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (C / Real.log 2))]
    with i hr
  intro m R cap T field F L k Y U₀ _ _ _ _ _ _ _ _ _ _ _ N _ M W _ data φ inj compat deg τ β σ D v card B law q P hq hN integral f J d bits im him hd hf hd' hb hj a u
  have hR : 0 < R := smoothR_pos _
  have hmain : cap*C ≤ T*Real.log 2 := by
    have hl : C ≤ R * Real.log 2 := (div_le_iff₀ h₂).mp hr
    unfold T cap
    rw [Real.rpow_add_one hR.ne']
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℝ)*R^c by positivity)]
  have bound : ((bits:ℝ)*Real.log 2+d*(2*Real.log p)+J*(G+e*(2*Real.log p)+Real.log p))/Real.log 2 ≤ T := by
    apply (div_le_iff₀ h₂).mpr
    unfold C at hmain
    linarith only [hmain,mul_le_mul_of_nonneg_right hb h₂.le,
      mul_le_mul_of_nonneg_right hd' (show 0 ≤ 2*Real.log p by positivity),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ G+e*(2*Real.log p)+Real.log p by positivity)]
  rintro ⟨k,y⟩ ⟨r,z⟩
  rw [productJet_blockDiagonal,Matrix.blockDiagonal_apply]
  by_cases hy : y = z
  · subst z
    simp only [ite_true,Matrix.of_apply]
    split
    · exact (run M W data φ inj compat deg τ β σ D v card B law q P hq hN integral y f J d bits im him hd hf u (k.val-r.val)
        ((Finset.sum_le_sum (fun j _ => Nat.sub_le (k.val j) (r.val j))).trans k.property.le)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) bound)
    simp <;> positivity
  simp [hy] <;> positivity


#print axioms manyPairRawFamilyScale
end
end Q484.JointCrystal.ManyNodeVectorModel
