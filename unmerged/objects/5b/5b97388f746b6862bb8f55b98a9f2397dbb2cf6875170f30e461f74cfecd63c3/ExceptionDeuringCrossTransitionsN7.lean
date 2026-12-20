import Q484.Crystal.ExceptionDeuringCrossOpenedN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G

variable (Z : WeierstrassCurve.Affine R)
local notation "N" => WeierstrassCurve.Affine.FunctionField (Z.map (algebraMap R K))
local notation "X₂" => traceGenericX (Z.map (algebraMap R K))
local notation "Y₂" => traceGenericY (Z.map (algebraMap R K))

theorem firstCrossTransitions {R U V H : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing H]
    [Algebra R U] [Algebra R V] [Algebra R H] [Algebra U H] [Algebra V H]
    (Z : WeierstrassCurve.Affine R)
    (a : Z.CoordinateRing →ₐ[R] U) (b : pdInfinityRing Z →ₐ[R] V)
    (h : pdAffineIntersection Z →ₐ[R] H)
    (ha : ∀ x, h (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = algebraMap U H (a x))
    (hb : ∀ y, h (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = algebraMap V H (b y)) :
    algebraMap V H (b (traceFrobT Z)) = algebraMap U H (a (traceFrobX Z)) * algebraMap V H (b (traceFrobZ Z)) ∧
    algebraMap U H (a (traceFrobY Z)) * algebraMap V H (b (traceFrobZ Z)) = 1 := by
  constructor
  · rw [← hb, ← ha, ← hb, ← map_mul h]
    exact congrArg h (pdOverlapIso_coordinates Z).2.2.1
  · rw [← ha, ← hb, ← map_mul h, ← map_one h]
    exact congrArg h (pdOverlapIso_coordinates Z).2.2.2
#print axioms firstCrossTransitions
theorem firstDeuringCrossTransitionsN7 (hy : Y₀ ≠ 0) (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M)
    {d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ (m X₂) (m Y₂) d₀ e₀ b₀ n) :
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
    ∀ result : Prop, (∀ {V J U H : Type} [CommRing V] [CommRing J] [CommRing U] [CommRing H]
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
      (a : Z.CoordinateRing →ₐ[R] U) (b : pdInfinityRing Z →ₐ[R] V)
      (h : pdAffineIntersection Z →ₐ[R] H)
      (ha : ∀ x, h (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = algebraMap U H (a x))
      (hb : ∀ y, h (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = algebraMap V H (b y))
      (ht : algebraMap V H (b (traceFrobT Z)) = algebraMap U H (a (traceFrobX Z)) * algebraMap V H (b (traceFrobZ Z)))
      (hz : algebraMap U H (a (traceFrobY Z)) * algebraMap V H (b (traceFrobZ Z)) = 1)
      (j : U →ₐ[R] M), Function.Injective j →
      (∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
        ((traceCurveExtension Z K).affine x))) →
      (∀ x, j (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) → result) → result := by
  intro A S
  refine Exists.imp (fun i => ?_) (firstDeuringCrossOpenedN7 (K:=K) W Z hy hy₂ m given)
  refine Exists.imp fun g => ?_
  refine Exists.imp fun f => ?_
  iterate 11 refine And.imp_right ?_
  refine Exists.imp fun B => ?_
  refine Exists.imp fun E => ?_
  refine Exists.imp fun D => ?_
  iterate 6 refine And.imp_right ?_
  intro opened result use
  apply opened result
  intro V J U H inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8 inst9 inst10 inst11 inst12 inst13 inst14 inst15 inst16 inst17 inst18 inst19 inst20 inst21 inst22 inst23 inst24 inst25 inst26 inst27 inst28 inst29 inst30 inst31 inst32 inst33 inst34 inst35 inst36 inst37 inst38 inst39 inst40 inst41 a b h ha hb j inj hja hji
  have tr := firstCrossTransitions Z a b h ha hb
  exact use (V:=V) (J:=J) (U:=U) (H:=H) a b h ha hb tr.1 tr.2 j inj hja hji
#print axioms firstDeuringCrossTransitionsN7
end Q484.Crystal.NeroFirstCopy
