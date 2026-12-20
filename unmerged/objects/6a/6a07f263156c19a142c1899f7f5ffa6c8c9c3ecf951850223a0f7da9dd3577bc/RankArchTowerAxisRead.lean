import Q484.HeightFull.RankArchTowerAxis
import Q484.HeightFull.RankArchTorusAxis
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open IntegralTorus Q484.Geometry Q484.Readout Q484.Crystal MarkedUnit
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem rankArchTowerAxisScale {B T Z F : Type} [AddCommGroup B] [AddCommGroup T]
    [AddCommGroup Z] [Field F] (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ)
    (S : B → T) (hs : ∀ x, p (S x) = x) (lift : Z →+ T) (scale : F)
    (z a : Z) (u : Additive Fˣ) (ha : lift a = (κ.symm u).val) :
    scale * (markedCoordinate p κ S hs (lift (z+a)) : F) =
      scale * (markedCoordinate p κ S hs (lift z) : F) * (u.toMul : F) := by
  rw [mul_assoc]
  apply congrArg (scale * ·)
  exact rankArchTorusAxis (I := Unit) (J := fun _ => Unit) (T := fun _ _ => T)
    (fun _ _ => p) (fun _ _ => κ) (fun _ _ => S) (fun _ _ => hs)
    (fun _ _ => lift) () z a 0 () () u ha

variable {I K F B : Type} [LinearOrder I] [Field K] [Field F] [Algebra K F] [AddCommGroup B]
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
  {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
  {N : ℕ} [NeZero N]
local notation "Pt" => fun X => schemePoints X (Over.mk (fieldSpecMap K F))

theorem rankArchTowerAxisRead
    (lT : ∀ j, G ⟶ T j) [∀ j, IsMonHom (lT j)]
    (incl : ∀ j, schemeTorus K Unit ⟶ T j)
    (basis : killedBy N (Pt G) ≃+ TorsionCoords I N)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (axis : ∀ (b : PairIndex I → ZMod N) (j : PairIndex I),
      (mapFieldPoints (lT j) (basis.symm (0,b)).val).toMul =
        unitPoint K F Unit (fun _ => (root (b j)).val) ≫ incl j)
    (p : ∀ j, Pt (T j) →+ B) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (hi : ∀ j u, ((κ j).symm u).val.toMul = unitPoint K F Unit (fun _ => u) ≫ incl j)
    (S : ∀ j, B → Pt (T j)) (hs : ∀ j x, p j (S j x) = x)
    (scale : PairIndex I → F) (U : AddSubgroup (Pt G)) :
    let ρ := fun j (a : Pt G) => scale j *
      (markedCoordinate (p j) (κ j) (S j) (hs j) (mapFieldPoints (lT j) a) : F)
    ∀ b j a, a ∈ U → ρ j (a+(basis.symm (0,b)).val) =
      ρ j a * ((root (b j)).val.toMul : F) := by
  intro ρ b j a _
  apply rankArchTowerAxisScale (p j) (κ j) (S j) (hs j) (mapFieldPoints (lT j)) (scale j)
    a (basis.symm (0,b)).val (root (b j)).val
  exact Additive.toMul.injective ((axis b j).trans (hi j _).symm)

#print axioms rankArchTowerAxisRead
end Q484.Height
