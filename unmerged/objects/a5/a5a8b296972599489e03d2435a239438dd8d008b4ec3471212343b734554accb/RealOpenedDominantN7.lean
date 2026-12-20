import Q484.Crystal.ExceptionDeuringRealBothOpenedN7
import Q484.Crystal.RealDominantN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
section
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


theorem firstDeuringRealOpenedDominantN7 (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M)
    (B : pdInfinityRing W) (E D : W.CoordinateRing)
    (opened : firstDeuringOpenedDataN7 (K:=K) W Z m B E D) :
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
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
      (j : U →ₐ[R] M), Function.Injective j → Function.Injective a →
      (∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
        ((traceCurveExtension Z K).affine x))) →
      (∀ x, j (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) →
      (∀ {L T P : Type} [Field L] [Algebra R L] [CommRing T] [CommRing P]
        (v : A →ₐ[R] L) (s : U →+* T) (q : P →+* T) (readT : T →+* L),
        (∀ o, readT (s (algebraMap W.CoordinateRing U (algebraMap R W.CoordinateRing o))) =
          algebraMap R L o) →
        (∀ d : A, X₀ = d.val → readT (s (algebraMap W.CoordinateRing U (traceFrobX W))) = v d) →
        (∀ d : A, Y₀ = d.val → readT (s (algebraMap W.CoordinateRing U (traceFrobY W))) = v d) →
        ∀ (w : Fin 2 → P) (den num : Fin 2 → A),
        (∀ l, v (den l) ≠ 0) →
        (den 0).val * m X₂ = (num 0).val →
        (den 1).val * m Y₂ = (num 1).val →
        (∀ l, v (den l) * readT (q (w l)) = v (num l)) →
        readT (s (a (traceFrobX Z))) = readT (q (w 0)) ∧
        readT (s (a (traceFrobY Z))) = readT (q (w 1))) → result) → result := by
  intro A result use
  apply opened result
  intro V J U H
  intros
  rename_i a b h ha hb j inj hjf hj read
  exact use (J:=J) a b h ha hb j inj
    (firstDeuringRealDominantN7 (K:=K) W Z hy₂ m a j hjf) hjf hj read
#print axioms firstDeuringRealOpenedDominantN7
end
end Q484.Crystal.NeroFirstCopy
