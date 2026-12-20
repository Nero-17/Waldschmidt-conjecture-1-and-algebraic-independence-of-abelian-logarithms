import Q484.HeightFull.GoodLineProjection
import Q484.HeightFull.GoodLineFixed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {R K J : Type} [CommRing R] [CommRing K] [Algebra R K]
    {X M : Over (Spec (.of R))} {G N : Over (Spec (.of K))}
local notation "F" => Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))

theorem goodLineAxisCompare (j : J) (c : schemeTorus K J ⟶ G) (e : G ⟶ (F).obj X)
    (p : X ⟶ M) (v : G ⟶ N) (a : schemeTorus K Unit ⟶ N)
    (b : schemeTorus R Unit ⟶ M) (s : N ⟶ (F).obj M)
    (hv : c ≫ v = torusProjection K J j ≫ a)
    (hp : e ≫ (F).map p = v ≫ s)
    (ha : a ≫ s = torusLift R K Unit ≫ (F).map b) :
    c ≫ e ≫ (F).map p = torusLift R K J ≫ (F).map (torusProjection R J j ≫ b) := by
  rw [hp, ← Category.assoc, hv, Category.assoc, ha,
    Functor.map_comp, ← Category.assoc (torusLift R K J), torusLift_projection, Category.assoc]

end Q484.Height

