import Q484.Curve.KernelFour
import Q484.Curve.EllipticCMRank

namespace Q484.Curve
open Module Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)
variable [DecidableEq DescentField] [DecidableEq Ω]
  (E : AbelianVariety ℚ) (t : E.pointsOver Ω ≃+ GeoPoints)
local notation "E₀" => ambientBase E.variety Ω
local notation "R" => (geometricEllipticEnd E t)

set_option maxHeartbeats 1800000

theorem cmCoverSumN7
    [Module.Finite ℤ ↥R] [FiniteDimensional ℚ (TensorProduct ℤ ℚ ↥R)]
    (hd : finrank ℚ (TensorProduct ℤ ℚ ↥R) ≤ 2)
    (sur : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : GeoPoints => n • x))
    (hi : ellipticCM algebraicI algebraicI_sq ∈ R)
    {m : ℕ} (g : Fin m → (E₀ ⟶ E₀)) (hg : ∀ i, IsMonHom (g i))
    (v : Fin m → geometricTrace GeoPoints) (hv : ∀ i, v i ∈ quinticTraceGroup) :
    ∃ y ∈ quinticTraceGroup, ∃ z ∈ quinticTraceGroup,
      (∑ i, traceAction (geometricEllipticAction E t (g i) (hg i)) 1 (v i)) =
        y + traceAction (ellipticCM algebraicI algebraicI_sq) 1 z := by
  choose a b hab using fun i => ellipticCM_of_rank E t hd sur hi (g i) (hg i)
  have decomp (i : Fin m) (x : GeoPoints) :
      geometricEllipticAction E t (g i) (hg i) x =
        a i • x + b i • ellipticCM algebraicI algebraicI_sq x := by
    obtain ⟨w, rfl⟩ := ((extendedPoints E).symm.trans t).surjective x
    rw [geometricEllipticAction_apply E t (g i) (hg i)]
    exact hab i w
  have term (i : Fin m) :
      traceAction (geometricEllipticAction E t (g i) (hg i)) 1 (v i) =
        a i • v i + traceAction (ellipticCM algebraicI algebraicI_sq) 1 (b i • v i) := by
    rw [map_zsmul]
    apply Subtype.ext
    funext j
    exact decomp i ((v i).val j)
  refine ⟨∑ i, a i • v i, ?_, ∑ i, b i • v i, ?_, ?_⟩
  · exact quinticTraceGroup.sum_mem fun i _ => quinticTraceGroup.zsmul_mem (hv i) _
  · exact quinticTraceGroup.sum_mem fun i _ => quinticTraceGroup.zsmul_mem (hv i) _
  · simp_rw [term]
    rw [Finset.sum_add_distrib, map_sum]

theorem kernelFourCMCoverN7
    [Module.Finite ℤ ↥R] [FiniteDimensional ℚ (TensorProduct ℤ ℚ ↥R)]
    (hd : finrank ℚ (TensorProduct ℤ ℚ ↥R) ≤ 2)
    (sur : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : GeoPoints => n • x))
    (hi : ellipticCM algebraicI algebraicI_sq ∈ R)
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (hr : pointKernelRank (X := (descentCurve DescentField).Point)
      (Y := (descentCurve ℚ).Point) globalPointTrace = 2)
    (L : GeoPoints →+ V) (a : K)
    (scalar : ∀ x, L (ellipticCM algebraicI algebraicI_sq x) = a • L x)
    (source : ∀ x ∈ logPreimage quinticTraceGroup (traceLog L) K,
      ∃ n : ℕ, 0 < n ∧ ∃ (m : ℕ) (g : Fin m → (E₀ ⟶ E₀)) (hg : ∀ i, IsMonHom (g i))
        (v : Fin m → geometricTrace GeoPoints), (∀ i, v i ∈ quinticTraceGroup) ∧
        n • x = ∑ i, traceAction (geometricEllipticAction E t (g i) (hg i)) 1 (v i)) :
    finrank ℚ (Submodule.span ℚ (rationalTensor _ ''
      logPreimage quinticTraceGroup (traceLog L) K)) = 4 := by
  refine kernelFour hr L a scalar ?_
  intro x hx
  obtain ⟨n, hn, m, g, hg, v, hv, eq⟩ := source x hx
  obtain ⟨y, hy, z, hz, split⟩ := cmCoverSumN7 E t hd sur hi g hg v hv
  exact ⟨n, hn, y, hy, z, hz, eq.trans split⟩

#print axioms kernelFourCMCoverN7
end
end Q484.Curve
