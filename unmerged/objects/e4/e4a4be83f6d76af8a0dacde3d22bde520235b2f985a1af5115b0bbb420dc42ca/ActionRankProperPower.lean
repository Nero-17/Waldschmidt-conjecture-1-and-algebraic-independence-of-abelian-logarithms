import Q484.HeightFull.GoodLineChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height

theorem actionRankProperPower {S : Scheme.{0}} (Y : Over S) [IsProper Y.hom]
    (I : Type) [Finite I] : IsProper (∏ᶜ fun _ : I => Y).hom :=
  goodLineFanProperty (@IsProper.{0}) (fun _ => by intros; infer_instance)
    (Pi.π (fun _ : I => Y)) (limit.isLimit (Discrete.functor (fun _ : I => Y)))
    (fun _ => by infer_instance)

#print axioms actionRankProperPower
end Q484.HeightFull
