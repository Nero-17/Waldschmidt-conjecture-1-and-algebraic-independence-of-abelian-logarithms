import Q484.CrystalFull.TransportIntegralMapsDenNe
import Q484.CrystalFull.TransportReferenceIntegralPair
namespace Q484.Crystal
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G
set_option maxHeartbeats 3000000
theorem transport_integral_maps_reference (hy : Y₀ ≠ 0) (u₀ : M →ₐ[K] M)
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
      (∀ x, jU (a x) = u₀ (i x)) ∧ (∀ y, jV (b y) = u₀ (g y)) ∧ (∀ z, jH (h z) = u₀ (f z)) ∧
      (∀ x, jU (a x) = u₀ (algebraMap (W.map (algebraMap R K)).CoordinateRing M
        ((traceCurveExtension W K).affine x))) ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) := by
  intro A S
  obtain ⟨xx,yy,d,e,b,rfl,rfl,rfl,hp,hc,eq,tt,zz,_,_⟩ := given
  have hd : d.val ≠ 0 := by
    obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg⟩ :=
      transport_integral_full_range (K:=K) W (fun _ => rfl) hy
    obtain ⟨B,E,D,hB,hE,hD,cp,cd,_⟩ :=
      transport_integral_opens_pair W i g f hi hg hf ia ib A S ri rg
        ⟨Y₀,Algebra.subset_adjoin (by simp)⟩ e d ⟨Y₀⁻¹,Algebra.subset_adjoin (by simp)⟩ b
        n hy' hz hc hp eq
    intro bad
    letI : Algebra R (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp
      (algebraMap R K)).toAlgebra
    apply transport_integral_maps_den_ne W (AlgebraicClosure K) E D cd
    apply hi
    rw [hD,bad,map_zero]
  apply transport_integral_maps_actual (K:=K) W hy u₀ d e b n hc hp eq hd xx yy
  · rw [map_div₀]; exact tt
  · rw [map_inv₀]; exact zz
#print axioms transport_integral_maps_reference
end Q484.Crystal
