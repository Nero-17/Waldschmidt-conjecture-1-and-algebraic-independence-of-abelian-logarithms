import Q484.CrystalFull.TransportReferenceReduction
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S U V U₁ V₁ k : Type u} [CommRing O] [CommRing S]
  [CommRing U] [CommRing V] [CommRing U₁] [CommRing V₁] [Field k] [Finite k] [Algebra O k]
set_option maxHeartbeats 3800000
theorem transport_reference_planes (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) (hO : Function.Surjective (algebraMap O k))
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, algebraMap O k x = δ y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r)
    (X : WeierstrassCurve.Affine O) (E : WeierstrassCurve.Affine k)
    (eq : E = X.map (algebraMap O k))
    [Algebra O U] [Algebra O V] [Algebra X.CoordinateRing U] [Algebra (pdInfinityRing X) V]
    [IsScalarTower O X.CoordinateRing U] [IsScalarTower O (pdInfinityRing X) V]
    [Algebra E.CoordinateRing U₁] [Algebra (pdInfinityRing E) V₁]
    (D : X.CoordinateRing) (B : pdInfinityRing X) (D₁ : E.CoordinateRing) (B₁ : pdInfinityRing E)
    [IsLocalization.Away D U] [IsLocalization.Away B V]
    [IsLocalization.Away D₁ U₁] [IsLocalization.Away B₁ V₁]
    (hd : (traceCurveExtension X k).affine D ≍ D₁)
    (hb : (traceCurveExtension X k).infinity B ≍ B₁)
    (l : U →+* U₁) (v : V →+* V₁)
    (hl : ∀ z, l (algebraMap X.CoordinateRing U z) =
      algebraMap E.CoordinateRing U₁ (eq.symm ▸ (traceCurveExtension X k).affine z))
    (hv : ∀ z, v (algebraMap (pdInfinityRing X) V z) =
      algebraMap (pdInfinityRing E) V₁ (eq.symm ▸ (traceCurveExtension X k).infinity z))
    (f : X.CoordinateRing →ₐ[O] U) (g : pdInfinityRing X →ₐ[O] V)
    (wl : E.CoordinateRing →+* U₁) (wr : pdInfinityRing E →+* V₁)
    (ht : ∀ i, l (f (![traceFrobX X,traceFrobY X] i)) = wl (![traceFrobX E,traceFrobY E] i))
    (hu : ∀ i, v (g (![traceFrobT X,traceFrobZ X] i)) = wr (![traceFrobT E,traceFrobZ E] i)) :
    ∀ᶠ m : ℕ in atTop,
      TransportReferenceChart p (r*m) α β δ ![traceFrobX X,traceFrobY X] ![traceFrobX E,traceFrobY E]
        ![f (traceFrobX X),f (traceFrobY X)] ![wl (traceFrobX E),wl (traceFrobY E)] ∧
      TransportReferenceChart p (r*m) α β δ ![traceFrobT X,traceFrobZ X] ![traceFrobT E,traceFrobZ E]
        ![g (traceFrobT X),g (traceFrobZ X)] ![wr (traceFrobT E),wr (traceFrobZ E)] := by
  subst E
  apply Eventually.and
  · apply transport_reference_reduction hp hq α (algebraMap O k) β δ sur hρ ker card dvd
      _ _ _ _ D D₁ (traceCurveExtension X k).affine.toRingHom l hO (eq_of_heq hd)
      hl _ (transport_plane_affine_base k X)
      (transport_plane_affine X) (transport_plane_affine _) (transport_plane_affine_kernel X k hO)
    intro i
    fin_cases i
    · exact ht 0
    · exact ht 1
  · apply transport_reference_reduction hp hq α (algebraMap O k) β δ sur hρ ker card dvd
      _ _ _ _ B B₁ (traceCurveExtension X k).infinity.toRingHom v hO (eq_of_heq hb)
      hv _ (transport_plane_infinity_base k X)
      (transport_plane_infinity X) (transport_plane_infinity _) (transport_plane_infinity_kernel X k hO)
    intro i
    fin_cases i
    · exact hu 0
    · exact hu 1
#print axioms transport_reference_planes
end Q484.Crystal
