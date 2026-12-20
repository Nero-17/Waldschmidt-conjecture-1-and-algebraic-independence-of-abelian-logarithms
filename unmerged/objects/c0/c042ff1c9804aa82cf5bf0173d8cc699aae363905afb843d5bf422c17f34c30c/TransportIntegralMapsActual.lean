import Q484.CrystalFull.TransportIntegralMapsRead
namespace Q484.Crystal
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G
set_option maxHeartbeats 3000000
theorem transport_integral_maps_actual (hy : Y₀ ≠ 0) (m : M →ₐ[K] M) :
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
    let S := Algebra.adjoin R ({X₀/Y₀,Y₀⁻¹} : Set M)
    let y : A := ⟨Y₀,Algebra.subset_adjoin (by simp)⟩
    let z : S := ⟨Y₀⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ (d e : A) (b : S) (n : ℕ), IsCoprime (y*e) d → IsCoprime z b →
      b.val = e.val^3 * z.val^n → d.val ≠ 0 →
      d.val * m X₀ ∈ A → d.val * m Y₀ ∈ A → b.val * m (X₀/Y₀) ∈ S → b.val * m (Y₀⁻¹) ∈ S →
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
      (f : pdAffineIntersection W →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x) ∧
      (∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x) ∧
      i (traceFrobX W) = X₀ ∧ i (traceFrobY W) = Y₀ ∧
      g (traceFrobT W) = X₀/Y₀ ∧ g (traceFrobZ W) = Y₀⁻¹ ∧ i.range = A ∧ g.range = S ∧
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b.val ∧ i E = e.val ∧ i D = d.val ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
          traceTransportOverlapMap W (traceFrobZ W)^n ∧
      ∀ {U V J H : Type u} [CommRing U] [CommRing V] [CommRing J] [CommRing H]
        [Algebra R U] [Algebra R V] [Algebra R J] [Algebra R H]
  [Algebra U H] [Algebra V H] [Algebra J H] [Algebra V J]
  [IsScalarTower R U H] [IsScalarTower R V H] [IsScalarTower R J H]
  [IsScalarTower V J H]
    [Algebra W.CoordinateRing J] [Algebra W.CoordinateRing H]
    [Algebra (pdInfinityRing W) J] [Algebra (pdInfinityRing W) V]
    [Algebra (pdAffineIntersection W) J]
    [IsScalarTower R (pdAffineIntersection W) J]
    [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) V J] [IsScalarTower W.CoordinateRing J H]
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing H]
    [IsScalarTower W.CoordinateRing U H]
    [IsLocalization.Away B V] [IsLocalization.Away D U]
    [IsLocalization.Away (traceFrobY W * E * D) H],
    ∃ (a : W.CoordinateRing →ₐ[R] U) (b : pdInfinityRing W →ₐ[R] V)
      (h : pdAffineIntersection W →ₐ[R] H),
      (∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (a x)) ∧
      (∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (b y)) ∧
      ∃ (jU : U →ₐ[R] M) (jV : V →ₐ[R] M) (jH : H →ₐ[R] M),
      Function.Injective jU ∧ Function.Injective jV ∧ Function.Injective jH ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) = i x) ∧
      (∀ y, jV (algebraMap (pdInfinityRing W) V y) = g y) ∧
      (∀ x, jU (a x) = m (i x)) ∧ (∀ y, jV (b y) = m (g y)) ∧ (∀ z, jH (h z) = m (f z)) ∧
      (∀ x, jU (a x) = m (algebraMap (W.map (algebraMap R K)).CoordinateRing M
        ((traceCurveExtension W K).affine x))) ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) := by
  intro A S y z d e b n hc hp eq hd xx yy tt zz
  let t : M →ₐ[R] M :=
    { m.toRingHom with
      commutes' := fun r => m.commutes (algebraMap R K r) }
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,pull⟩ :=
    transport_integral_maps_generic (K:=K) W (fun _ => rfl) hy t d e b n hc hp eq hd xx yy tt zz
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,?_⟩
  intro U V J H
  intros
  obtain ⟨a,q,h,ha,hq,jU,jV,jH,iu,iv,ih,hu,hv,pa,pq,ph⟩ :=
    pull (U:=U) (V:=V) (J:=J) (H:=H)
  exact ⟨a,q,h,ha,hq,jU,jV,jH,iu,iv,ih,hu,hv,pa,pq,ph,
    transport_integral_maps_actual_read (F:=K) W i hx hy' m a jU hu pa⟩
#print axioms transport_integral_maps_actual
end Q484.Crystal
