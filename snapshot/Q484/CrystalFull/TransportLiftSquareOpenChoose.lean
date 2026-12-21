import Q484.CrystalFull.TransportLiftSquareOpenPush
import Q484.CrystalFull.TransportLiftSquareFactor
namespace Q484.Crystal
open MvPolynomial
universe u
variable {S k B : Type u} [CommRing S] [CommRing k] [CommRing B]
set_option maxHeartbeats 1800000

theorem transport_open_choose (W : WeierstrassCurve.Affine k)
    (δ : S →+* k) (sur : Function.Surjective δ)
    (b : pdInfinityRing W) (e d : W.CoordinateRing) (n : ℕ)
    (hb : IsCoprime (traceFrobZ W) b) (hd : IsCoprime (traceFrobY W * e) d)
    (h : traceTransportOverlapMap W b =
      algebraMap W.CoordinateRing (pdAffineIntersection W) e ^ 3 *
        traceTransportOverlapMap W (traceFrobZ W) ^ n) :
    ∃ P Q D : MvPolynomial (Fin 2) S,
      transportDenB W (map δ P) = b ∧ transportDenA W (map δ Q) = e ∧
      transportDenA W (map δ D) = d ∧ TransportOpenEquation W (map δ P) (map δ Q) (map δ D) n := by
  obtain ⟨p,hp⟩ := transport_plane_infinity W b
  obtain ⟨q,hq⟩ := transport_plane_affine W e
  obtain ⟨r,hr⟩ := transport_plane_affine W d
  obtain ⟨P,rfl⟩ := MvPolynomial.map_surjective δ sur p
  obtain ⟨Q,rfl⟩ := MvPolynomial.map_surjective δ sur q
  obtain ⟨D,rfl⟩ := MvPolynomial.map_surjective δ sur r
  change transportDenB W (map δ P) = b at hp
  change transportDenA W (map δ Q) = e at hq
  change transportDenA W (map δ D) = d at hr
  refine ⟨P,Q,D,hp,hq,hr,?_⟩
  unfold TransportOpenEquation
  rw [hp,hq,hr]
  exact ⟨hb,hd,h⟩

theorem transport_open_thickening (W : WeierstrassCurve.Affine S) (p m : ℕ)
    (ι : S →+* B) (δ : S →+* k) (sur : Function.Surjective δ)
    (ker : RingHom.ker δ = Ideal.span {(p:S)})
    (b e d : MvPolynomial (Fin 2) S) (n : ℕ)
    (h : TransportOpenEquation (W.map δ) (map δ b) (map δ e) (map δ d) n) :
    let π := (Ideal.Quotient.mk ((Ideal.span {(p:B)})^(m+1))).comp ι
    let E := W.map π
    let b' := transportDenB E (map π b)
    let c' := traceFrobY E * transportDenA E (map π e)
    let d' := transportDenA E (map π d)
    IsCoprime (traceFrobZ E) b' ∧ IsCoprime c' d' ∧
      IsLocalization.Away c' (Localization.Away (traceTransportOverlapMap E b')) := by
  obtain ⟨i,j,_,s,_,nil,_,_,comm⟩ := transport_level_compatible p m ι δ sur ker
  letI := i
  letI := j
  exact transport_open_push W _ δ (algebraMap k (B ⧸ Ideal.span {(p:B)})) comm s nil b e d n h
#print axioms transport_open_choose
#print axioms transport_open_thickening
end Q484.Crystal
