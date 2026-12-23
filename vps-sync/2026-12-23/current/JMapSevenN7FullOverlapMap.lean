import JMapSevenN7UniformReductionRadius
import JPackSevenOverlapKernel

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

private theorem fullOverlapLift {O E I : Type} [CommRing O] [Field E]
    (coeffMap : O →+* E) (π : O) (T : I → Set (I → E)) (j r : I)
    (changeChart : ∀ v : T j, v.val r ≠ 0 → (fun k => v.val k / v.val r) ∈ T r) :
    let C := fun i : I => ⨅ v : T i, RingHom.ker (n7_chart_map coeffMap v.val)
    let R := fun i => MvPolynomial I O ⧸ C i
    let z := fun i k => Ideal.Quotient.mk (C i) (MvPolynomial.X k)
    let c := fun i => (Ideal.Quotient.mk (C i)).comp MvPolynomial.C
    let m := algebraMap (R j) (Localization.Away (z j r))
    ∃ (u : Localization.Away (z j r)) (θ : R r →+* Localization.Away (z j r)),
      m (z j r) * u = 1 ∧ (∀ k, θ (z r k) = m (z j k) * u) ∧
      θ.comp (c r) = m.comp (c j) ∧ θ (c r π) = m (c j π) := by
  intro C R z c m
  let e : T j → R j →+* E := fun v =>
    Ideal.Quotient.lift (C j) (n7_chart_map coeffMap v.val)
      (fun _ h => by unfold C at h; exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp h v))
  have sep (b : R j) (hb : ∀ v, e v b = 0) : b = 0 := by
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    unfold C
    exact Ideal.mem_iInf.mpr fun v => RingHom.mem_ker.mpr (hb v)
  have ec (v : T j) : (e v).comp (c j) = coeffMap := by
    apply RingHom.ext
    intro a
    change n7_chart_map coeffMap v.val (MvPolynomial.C a) = coeffMap a
    simp [n7_chart_map]
  have ez (v : T j) (k : I) : e v (z j k) = v.val k := by
    change n7_chart_map coeffMap v.val (MvPolynomial.X k) = v.val k
    simp [n7_chart_map]
  have unit : IsUnit (m (z j r)) := IsLocalization.map_units (Localization.Away (z j r))
    (⟨z j r,1,pow_one _⟩ : Submonoid.powers (z j r))
  obtain ⟨w,hw⟩ := unit
  let u : Localization.Away (z j r) := ↑w⁻¹
  have hu : m (z j r) * u = 1 := by rw [← hw]; exact Units.mul_inv w
  let φ := n7_chart_map (m.comp (c j)) (fun k => m (z j k) * u)
  have kill : ∀ q ∈ C r, φ q = 0 := by
    intro q hq
    apply n7_overlap_kernel e sep (z j r) (z j) (c j) q u hu
    intro v hv
    rw [ez] at hv
    rw [ec]
    simp only [ez]
    unfold C at hq
    exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp hq ⟨_,changeChart v hv⟩)
  let θ : R r →+* Localization.Away (z j r) := Ideal.Quotient.lift (C r) φ kill
  have hc : θ.comp (c r) = m.comp (c j) := by
    apply RingHom.ext
    intro a
    change φ (MvPolynomial.C a) = (m.comp (c j)) a
    simp [φ,n7_chart_map]
  refine ⟨u,θ,hu,?_,hc,DFunLike.congr_fun hc π⟩
  intro k
  change φ (MvPolynomial.X k) = m (z j k) * u
  simp [φ,n7_chart_map]

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullOverlapMap {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (j r : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := fun i : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) i),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) i h k}
    let C := fun i : I => ⨅ v : T i, RingHom.ker (n7_chart_map coeffMap v.val)
    let R := fun i => MvPolynomial I O ⧸ C i
    let z := fun i k => Ideal.Quotient.mk (C i) (MvPolynomial.X k)
    let c := fun i => (Ideal.Quotient.mk (C i)).comp MvPolynomial.C
    let m := algebraMap (R j) (Localization.Away (z j r))
    ∃ (u : Localization.Away (z j r)) (θ : R r →+* Localization.Away (z j r)),
      m (z j r) * u = 1 ∧ (∀ k, θ (z r k) = m (z j k) * u) ∧
      θ.comp (c r) = m.comp (c j) ∧ θ (c r π) = m (c j π) := by
  intro O coeffMap T
  refine fullOverlapLift coeffMap π T j r ?_
  intro v hv
  obtain ⟨Q,hj,ha⟩ := v.property
  have hn : affineCoord (Q.toMul.left ≫ f) j hj r ≠ 0 := (ha r) ▸ hv
  have hr := (affineCoord_ne (Q.toMul.left ≫ f) j hj r).mp hn
  refine ⟨Q,hr,?_⟩
  intro k
  apply (div_eq_iff hv).mpr
  rw [ha k,ha r,mul_comm]
  exact affineCoord_mul (Q.toMul.left ≫ f) j r hj hr k

#print axioms n7FullOverlapMap
end
end Q484.PackSeven
