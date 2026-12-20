import Q484.CrystalFull.TransportIntegralMapsReference
import Q484.CrystalFull.TransportAvoidKernelDouble
namespace Q484.Crystal
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G
set_option maxHeartbeats 6500000
theorem transport_integral_maps_opened (hy : Y₀ ≠ 0) (u₀ : M →ₐ[K] M)
    {d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ (u₀ X₀) (u₀ Y₀) d₀ e₀ b₀ n) :
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
    let S := Algebra.adjoin R ({X₀/Y₀,Y₀⁻¹} : Set M)
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
      (f : pdAffineIntersection W →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x) ∧
      (∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x) ∧
      i (traceFrobX W) = X₀ ∧ i (traceFrobY W) = Y₀ ∧
      g (traceFrobT W) = X₀/Y₀ ∧ g (traceFrobZ W) = Y₀⁻¹ ∧ i.range = A ∧ g.range = S ∧
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b₀ ∧ i E = e₀ ∧ i D = d₀ ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
          traceTransportOverlapMap W (traceFrobZ W)^n ∧
    ∃ (V J U H : Type u) (_ : CommRing V) (_ : CommRing J) (_ : CommRing U) (_ : CommRing H)
   (_ : Algebra R V) (_ : Algebra R J) (_ : Algebra R U) (_ : Algebra R H)
   (_ : Algebra W.CoordinateRing J) (_ : Algebra (pdInfinityRing W) J) (_ : Algebra V J)
   (_ : Algebra (pdAffineIntersection W) J) (_ : Algebra (pdInfinityRing W) V)
   (_ : IsScalarTower R V J) (_ : IsScalarTower R W.CoordinateRing J) (_ : IsScalarTower R (pdInfinityRing W) J) (_ : IsScalarTower R (pdAffineIntersection W) J) (_ : IsScalarTower R (pdInfinityRing W) V)
   (_ : IsScalarTower W.CoordinateRing (pdAffineIntersection W) J)
   (_ : IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J) (_ : IsScalarTower (pdInfinityRing W) V J)
   (_ : Algebra V H) (_ : Algebra W.CoordinateRing H) (_ : Algebra U H) (_ : Algebra J H) (_ : Algebra W.CoordinateRing U)
   (_ : IsScalarTower R V H) (_ : IsScalarTower R W.CoordinateRing H) (_ : IsScalarTower R U H)
   (_ : IsScalarTower R J H) (_ : IsScalarTower R W.CoordinateRing U)
   (_ : IsScalarTower V J H) (_ : IsScalarTower W.CoordinateRing J H) (_ : IsScalarTower W.CoordinateRing U H)
   (_ : IsLocalization.Away (traceFrobZ W * B) J) (_ : IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) J) (_ : IsLocalization.Away (traceFrobY W * E) J) (_ : IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * E)) H) (_ : IsLocalization.Away B V) (_ : IsLocalization.Away D U) (_ : IsLocalization.Away ((traceFrobY W * E)*D) H),
    ∃ (a : W.CoordinateRing →ₐ[R] U) (b : pdInfinityRing W →ₐ[R] V)
      (h : pdAffineIntersection W →ₐ[R] H),
      (∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (a x)) ∧
      (∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (b y)) ∧
      ∃ (jU : U →ₐ[R] M) (jV : V →ₐ[R] M) (jH : H →ₐ[R] M),
      Function.Injective jU ∧ Function.Injective jV ∧ Function.Injective jH ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) = i x) ∧
      (∀ y, jV (algebraMap (pdInfinityRing W) V y) = g y) ∧
      (∀ x, jU (a x) = u₀ (i x)) ∧ (∀ y, jV (b y) = u₀ (g y)) ∧ (∀ z, jH (h z) = u₀ (f z)) ∧
      (∀ x, jU (a x) = u₀ (algebraMap (W.map (algebraMap R K)).CoordinateRing M
        ((traceCurveExtension W K).affine x))) ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) := by
  intro A S
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,maps⟩ :=
    transport_integral_maps_reference (K:=K) W hy u₀ given
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,?_⟩
  let V := Localization.Away B
  let J := Localization.Away (traceTransportOverlapMap W B)
  let U := Localization.Away D
  let H := Localization.Away (algebraMap W.CoordinateRing J D)
  have hu : IsUnit (traceTransportOverlapMap W (traceFrobZ W)) := by
    letI := trace_transport_overlap_localization W
    exact IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.root (pdInfinityPolynomial W))
  letI : IsLocalization.Away (algebraMap W.CoordinateRing (pdAffineIntersection W) E) J :=
    transport_away_nil (traceTransportOverlapMap W B) _ _ (hu.pow n)
      (by rw [ov,sub_self]; exact ⟨1,pow_one _⟩)
  letI hj : IsLocalization.Away (traceFrobY W * E) J :=
    IsLocalization.Away.mul' (pdAffineIntersection W) J (traceFrobY W) E
  obtain ⟨a,z,i1,i2,i3,i4,j1,j2,j3,j4⟩ := transport_double_rings W B E D hj
  letI : Algebra V J := a
  letI : Algebra U H := z
  refine ⟨V,J,U,H,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  exact maps (U:=U) (V:=V) (J:=J) (H:=H)
#print axioms transport_integral_maps_opened
end Q484.Crystal
