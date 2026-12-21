import JKHeightQuadratic
import JLHeightProduct
import JHeightField

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem silverman_segre_bound {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (q : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (bound : silvermanWitnessBound (A := A) e h C) :
    (∀ (m : ℕ) z, h (m • z) + h (-(m • z)) = (m : ℝ)^2 * (h z + h (-z))) ∧
    (∀ z, h (-z) + h (- -z) = h z + h (-z)) ∧
    ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (a b : Fin n)
      (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
      (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
      (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
      (w : Fin n × Fin n → T), w (a,b) = 1 ∧
      (∀ i j, T.val (w (i,j)) = pivotRatios e a z ha i * pivotRatios e b (-z) hb j) ∧
      |Height.logHeight w / Module.finrank ℚ T - (h z + h (-z))| ≤ 2*C := by
  refine ⟨fun m z => ?_, fun z => ?_, ?_⟩
  · rw [← smul_neg, q, q, mul_add]
  · rw [neg_neg, add_comm]
  intro z
  obtain ⟨a,ha,F,fF,nF,kF,σ,x,hx,rx,bx⟩ := bound z
  obtain ⟨b,hb,L,fL,nL,kL,τ,y,hy,ry,by'⟩ := bound (-z)
  obtain ⟨T,nf,t,ht⟩ := heightCoordinatesField
    (Sum.elim (pivotRatios e a z ha) (pivotRatios e b (-z) hb))
  letI : NumberField T := nf
  let u := fun i : Fin n => t (Sum.inl i)
  let v := fun i : Fin n => t (Sum.inr i)
  have hu (i) : T.val (u i) = pivotRatios e a z ha i := ht (Sum.inl i)
  have hv (i) : T.val (v i) = pivotRatios e b (-z) hb i := ht (Sum.inr i)
  have ua : u a = 1 := T.val.injective (by
    change T.val (u a) = T.val (1 : T)
    rw [hu, pivotRatios_diag, map_one])
  have vb : v b = 1 := T.val.injective (by
    change T.val (v b) = T.val (1 : T)
    rw [hv, pivotRatios_diag, map_one])
  let w := fun p : Fin n × Fin n => u p.1 * v p.2
  have hw : w (a,b) = 1 := by change u a * v b = 1; rw [ua, vb, one_mul]
  refine ⟨a,b,ha,hb,T,nf,w,hw,?_,?_⟩
  · intro i j
    change T.val (u i * v j) = _
    rw [map_mul, hu, hv]
  have compare {M : Type} [Field M] [NumberField M] [Algebra K M]
      (s : M →ₐ[K] AlgebraicClosure K) (r : Fin n → M) (c : Fin n)
      (hc : r c ≠ 0) (p : Fin n → T)
      (hr : ∀ i, s (r i / r c) = T.val (p i)) :
      affineHeight p = Height.logHeight r / Module.finrank ℚ M := by
    have he := affineHeight_common_field s T.val (fun i => r i / r c) p hr
    have eq : (fun i => r i / r c) = (r c)⁻¹ • r := by
      funext i
      change r i / r c = (r c)⁻¹ * r i
      rw [div_eq_mul_inv, mul_comm]
    rw [← he, affineHeight_eq_of_one_coord (fun i => r i / r c) c (div_self hc),
        eq, Height.logHeight_smul_eq_logHeight r (inv_ne_zero hc)]
  rw [← affineHeight_eq_of_one_coord w (a,b) hw]
  change |affineHeight (fun p : Fin n × Fin n => u p.1 * v p.2) - _| ≤ _
  rw [affineHeight_product_pivots u v a b ua vb,
      compare σ x a hx u (fun i => (rx i).trans (hu i).symm),
      compare τ y b hy v (fun i => (ry i).trans (hv i).symm)]
  rw [abs_le] at bx by' ⊢
  constructor <;> linarith

#print axioms silverman_segre_bound
end Q484.AddChange
