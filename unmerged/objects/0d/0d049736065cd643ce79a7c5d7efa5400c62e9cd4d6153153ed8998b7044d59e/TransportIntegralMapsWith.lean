import Q484.CrystalFull.TransportIntegralMapsChosen
namespace Q484.Crystal
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
theorem transport_integral_maps_with (hy : Y₀ ≠ 0) (u₀ : M →ₐ[K] M)
    {d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ (u₀ X₀) (u₀ Y₀) d₀ e₀ b₀ n)
    (B : pdInfinityRing W) (E D : W.CoordinateRing)
    (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
    (f : pdAffineIntersection W →ₐ[R] M)
    (ia : ∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x)
    (hx : i (traceFrobX W) = X₀) (hy' : i (traceFrobY W) = Y₀)
    (ht : g (traceFrobT W) = X₀/Y₀) (hz : g (traceFrobZ W) = Y₀⁻¹)
    (hB : g B = b₀) (hE : i E = e₀) (hD : i D = d₀) {P : Prop}
    (use : ∀ {V J U H : Type u} [CommRing V] [CommRing J] [CommRing U] [CommRing H]
   [Algebra R V] [Algebra R J] [Algebra R U] [Algebra R H]
   [Algebra W.CoordinateRing J] [Algebra (pdInfinityRing W) J] [Algebra V J]
   [Algebra (pdAffineIntersection W) J] [Algebra (pdInfinityRing W) V]
   [IsScalarTower R V J] [IsScalarTower R W.CoordinateRing J] [IsScalarTower R (pdInfinityRing W) J] [IsScalarTower R (pdAffineIntersection W) J] [IsScalarTower R (pdInfinityRing W) V]
   [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
   [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J] [IsScalarTower (pdInfinityRing W) V J]
   [Algebra V H] [Algebra W.CoordinateRing H] [Algebra U H] [Algebra J H] [Algebra W.CoordinateRing U]
   [IsScalarTower R V H] [IsScalarTower R W.CoordinateRing H] [IsScalarTower R U H]
   [IsScalarTower R J H] [IsScalarTower R W.CoordinateRing U]
   [IsScalarTower V J H] [IsScalarTower W.CoordinateRing J H] [IsScalarTower W.CoordinateRing U H]
   [IsLocalization.Away (traceFrobZ W * B) J] [IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) J] [IsLocalization.Away (traceFrobY W * E) J] [IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * E)) H] [IsLocalization.Away B V] [IsLocalization.Away D U] [IsLocalization.Away ((traceFrobY W * E)*D) H]
      (a : W.CoordinateRing →ₐ[R] U) (b : pdInfinityRing W →ₐ[R] V)
      (h : pdAffineIntersection W →ₐ[R] H)
      (ha : ∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (a x))
      (hb : ∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (b y))
      (j : U →ₐ[R] M), Function.Injective j →
      (∀ x, j (a x) = u₀ (algebraMap (W.map (algebraMap R K)).CoordinateRing M
        ((traceCurveExtension W K).affine x))) →
      (∀ x, j (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) → P) : P := by
  have data := transport_integral_maps_chosen (K:=K) W hy u₀ given B E D i g f ia hx hy' ht hz hB hE hD
  refine data.elim fun V data => ?_
  refine data.elim fun J data => ?_
  refine data.elim fun U data => ?_
  refine data.elim fun H data => ?_
  refine data.elim fun I0 data => ?_
  refine data.elim fun I1 data => ?_
  refine data.elim fun I2 data => ?_
  refine data.elim fun I3 data => ?_
  refine data.elim fun I4 data => ?_
  refine data.elim fun I5 data => ?_
  refine data.elim fun I6 data => ?_
  refine data.elim fun I7 data => ?_
  refine data.elim fun I8 data => ?_
  refine data.elim fun I9 data => ?_
  refine data.elim fun I10 data => ?_
  refine data.elim fun I11 data => ?_
  refine data.elim fun I12 data => ?_
  refine data.elim fun I13 data => ?_
  refine data.elim fun I14 data => ?_
  refine data.elim fun I15 data => ?_
  refine data.elim fun I16 data => ?_
  refine data.elim fun I17 data => ?_
  refine data.elim fun I18 data => ?_
  refine data.elim fun I19 data => ?_
  refine data.elim fun I20 data => ?_
  refine data.elim fun I21 data => ?_
  refine data.elim fun I22 data => ?_
  refine data.elim fun I23 data => ?_
  refine data.elim fun I24 data => ?_
  refine data.elim fun I25 data => ?_
  refine data.elim fun I26 data => ?_
  refine data.elim fun I27 data => ?_
  refine data.elim fun I28 data => ?_
  refine data.elim fun I29 data => ?_
  refine data.elim fun I30 data => ?_
  refine data.elim fun I31 data => ?_
  refine data.elim fun I32 data => ?_
  refine data.elim fun I33 data => ?_
  refine data.elim fun I34 data => ?_
  refine data.elim fun I35 data => ?_
  refine data.elim fun I36 data => ?_
  refine data.elim fun I37 data => ?_
  refine data.elim fun I38 data => ?_
  refine data.elim fun I39 data => ?_
  refine data.elim fun I40 data => ?_
  refine data.elim fun a data => ?_
  refine data.elim fun b data => ?_
  refine data.elim fun h data => ?_
  have ha := data.1
  have hb := data.2.1
  refine data.2.2.elim fun j rem => rem.elim fun jV rem => rem.elim fun jH rest => ?_
  exact use (V:=V) (J:=J) (U:=U) (H:=H) a b h ha hb j rest.1 rest.2.2.2.2.2.2.2.2.1 rest.2.2.2.2.2.2.2.2.2
#print axioms transport_integral_maps_with
end Q484.Crystal
