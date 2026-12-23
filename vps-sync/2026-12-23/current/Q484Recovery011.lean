import Q484Recovery006
import JPackSevenLocalizeSat
import JPackSevenChartRing
open Q484.Main
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem n7_recovery011_chart_restriction
    {O I S : Type} [CommRing O] [CommRing S]
    (c : O →+* S) (x : I → S) (π : O) (i r : I) :
    let R := N7ChartRing c x
    let z := fun k : I => Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X k)
    let t := algebraMap O R π
    let B := Localization.Away (z r)
    let f := algebraMap R B
    let J := Ideal.span (Set.range (fun _ : Unit => z i))
    let H := Ideal.span (Set.range (fun _ : Unit => f (z i)))
    let g := algebraMap B (Localization.Away (f t))
    (∀ D : Ideal R, Ideal.map f (JPGeoSatIdeal t D) = JPGeoSatIdeal (f t) (Ideal.map f D)) ∧
      Ideal.map f (JPGeoSatIdeal t J) = JPGeoSatIdeal (f t) H ∧
      Ideal.map g (Ideal.map f (JPGeoSatIdeal t J)) = Ideal.map g H := by
  intro R z t B f J H g
  have h : Ideal.map f (JPGeoSatIdeal t J) = JPGeoSatIdeal (f t) H :=
    n7_overlap_hyperplane t (z i) (z r)
  refine ⟨fun D => n7_localize_saturation (B := B) (Submonoid.powers (z r)) t D,h,?_⟩
  rw [h]
  exact (n7_recovery006_flat_closure (f t) H).1

end Q484.PackSeven
