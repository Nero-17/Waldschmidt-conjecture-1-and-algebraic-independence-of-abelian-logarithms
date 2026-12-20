import Q484.CrystalFull.TransportLiftSquareOpenLevel
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R T S k : Type u} [CommRing R] [CommRing T] [CommRing S] [CommRing k] [Algebra R T]
set_option maxHeartbeats 1700000

theorem transport_open_push (W : WeierstrassCurve.Affine S)
    (π : S →+* R) (δ : S →+* k) (ι : k →+* T)
    (comm : ∀ z, ι (δ z) = algebraMap R T (π z))
    (sur : Function.Surjective (algebraMap R T))
    (nil : ∀ z, algebraMap R T z = 0 → IsNilpotent z)
    (b e d : MvPolynomial (Fin 2) S) (n : ℕ)
    (h : TransportOpenEquation (W.map δ) (map δ b) (map δ e) (map δ d) n) :
    let E := W.map π
    let B := transportDenB E (map π b)
    let C := traceFrobY E * transportDenA E (map π e)
    let D := transportDenA E (map π d)
    IsCoprime (traceFrobZ E) B ∧ IsCoprime C D ∧
      IsLocalization.Away C (Localization.Away (traceTransportOverlapMap E B)) := by
  have ht : TransportOpenEquation ((W.map π).map (algebraMap R T))
      (map (algebraMap R T) (map π b)) (map (algebraMap R T) (map π e))
      (map (algebraMap R T) (map π d)) n := by
    letI := ι.toAlgebra
    have ht := TransportOpenEquation.map_ring _ _ _ _ _ h ι
    have eq : ι.comp δ = (algebraMap R T).comp π := RingHom.ext comm
    simp only [WeierstrassCurve.Affine.map,WeierstrassCurve.map_map,MvPolynomial.map_map,eq] at ht ⊢
    exact ht
  apply transport_open_level (T:=T) (W.map π) sur nil _ _ _ n
  simp only [transportDenA,transportDenB,transport_plane_affine_base,transport_plane_infinity_base]
  exact ht
#print axioms transport_open_push
end Q484.Crystal

