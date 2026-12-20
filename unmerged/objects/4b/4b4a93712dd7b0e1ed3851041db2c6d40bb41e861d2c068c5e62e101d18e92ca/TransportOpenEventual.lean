import Q484.CrystalFull.TransportOpenRepresent
import Q484.CrystalFull.TransportFractionCoefficients
import Q484.CrystalFull.TransportLiftSquareFixed
namespace Q484.Crystal
open Filter MvPolynomial
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {p r d : ℕ} {O S k : Type u} [CommRing O] [CommRing S] [Field k] [Finite k]
    [Algebra O k] [Algebra S k] (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) (β : S →+* traceTransportBall K)
    (hρ : ∀ x y, algebraMap O k x = algebraMap S k y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker (algebraMap S k) = Ideal.span {(p:S)})
    (card : Nat.card k = p^d) (dvd : d ∣ r)
include hp hq hρ ker card dvd
theorem transport_open_coeff (P : MvPolynomial (Fin 2) O) (Q : MvPolynomial (Fin 2) S)
    (hPQ : map (algebraMap O k) P = map (algebraMap S k) Q) :
    ∀ᶠ m : ℕ in atTop, ∀ {R : Type u} [CommRing R] (π : traceTransportBall K →+* R) j,
      (map (π.comp β) Q).coeff j - ((map (π.comp α) P).coeff j)^(p^(r*m)) ∈
        Ideal.span {(p:R)} := by
  have h := transport_fraction_coefficients hp hq (fun _ : Unit => map α P)
    (fun _ => map β Q) (fun _ j => by
      rw [coeff_map,coeff_map]
      apply hρ
      rw [← coeff_map,← coeff_map,hPQ])
    (fun _ => transport_fixed_polynomial (algebraMap S k) ker card dvd β Q)
  filter_upwards [h] with m hm R _ π j
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hm () j)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨π z,?_⟩
  rw [← MvPolynomial.map_map,← MvPolynomial.map_map,coeff_map π,coeff_map π,
    ← _root_.map_pow π,← _root_.map_sub π,hz,_root_.map_mul π,map_natCast]
#print axioms transport_open_coeff

theorem transport_open_eventual
    (X : WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine S)
    (E : WeierstrassCurve.Affine k)
    (eq₁ : X.map (algebraMap O k) = E) (eq₂ : Y.map (algebraMap S k) = E)
    (sur : Function.Surjective (algebraMap O k))
    (b : pdInfinityRing X) (e t : X.CoordinateRing)
    (b' : pdInfinityRing Y) (e' t' : Y.CoordinateRing)
    (hb : HEq ((traceCurveExtension X k).infinity b) ((traceCurveExtension Y k).infinity b'))
    (he : HEq ((traceCurveExtension X k).affine e) ((traceCurveExtension Y k).affine e'))
    (ht : HEq ((traceCurveExtension X k).affine t) ((traceCurveExtension Y k).affine t')) :
    ∀ᶠ m : ℕ in atTop, ∀ {R : Type u} [CommRing R] (π : traceTransportBall K →+* R),
      letI : Algebra O R := (π.comp α).toAlgebra
      letI : Algebra S R := (π.comp β).toAlgebra
      let A := X.map (algebraMap O R)
      let W := Y.map (algebraMap S R)
      ∃ aP aQ bP bQ cP cQ dP dQ : MvPolynomial (Fin 2) R,
        (∀ j, aQ.coeff j - (aP.coeff j)^(p^(r*m)) ∈ Ideal.span {(p:R)}) ∧
        eval₂ (algebraMap R (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A] aP =
          traceFrobZ A ∧
        eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] aQ =
          traceFrobZ W ∧
        (∀ j, bQ.coeff j - (bP.coeff j)^(p^(r*m)) ∈ Ideal.span {(p:R)}) ∧
        eval₂ (algebraMap R (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A] bP =
          (traceCurveExtension X R).infinity b ∧
        eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] bQ =
          (traceCurveExtension Y R).infinity b' ∧
        (∀ j, cQ.coeff j - (cP.coeff j)^(p^(r*m)) ∈ Ideal.span {(p:R)}) ∧
        eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing A)) ![traceFrobX A,traceFrobY A] cP =
          (traceCurveExtension X R).affine (traceFrobY X * e) ∧
        eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing W)) ![traceFrobX W,traceFrobY W] cQ =
          (traceCurveExtension Y R).affine (traceFrobY Y * e') ∧
        (∀ j, dQ.coeff j - (dP.coeff j)^(p^(r*m)) ∈ Ideal.span {(p:R)}) ∧
        eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing A)) ![traceFrobX A,traceFrobY A] dP =
          (traceCurveExtension X R).affine t ∧
        eval₂ (algebraMap R (WeierstrassCurve.Affine.CoordinateRing W)) ![traceFrobX W,traceFrobY W] dQ =
          (traceCurveExtension Y R).affine t' := by
  have eq := eq₁.trans eq₂.symm
  have ha : HEq ((traceCurveExtension X k).infinity (traceFrobZ X))
      ((traceCurveExtension Y k).infinity (traceFrobZ Y)) := by
    rw [(traceCurveExtension X k).z,(traceCurveExtension Y k).z]
    exact (show ∀ A B : WeierstrassCurve.Affine k, A=B → HEq (traceFrobZ A) (traceFrobZ B)
      from fun A B h => by subst B; rfl) _ _ eq
  have hc : HEq ((traceCurveExtension X k).affine (traceFrobY X * e))
      ((traceCurveExtension Y k).affine (traceFrobY Y * e')) := by
    rw [map_mul,map_mul,(traceCurveExtension X k).y,(traceCurveExtension Y k).y]
    exact (show ∀ (A B : WeierstrassCurve.Affine k) (u : A.CoordinateRing) (v : B.CoordinateRing),
      A=B → HEq u v → HEq (traceFrobY A * u) (traceFrobY B * v)
      from fun A B u v h huv => by subst B; cases eq_of_heq huv; rfl) _ _ _ _ eq he
  obtain ⟨aP,aQ,haPQ,haP,haQ⟩ := transport_open_infinity_pair X Y eq sur _ _ ha
  obtain ⟨bP,bQ,hbPQ,hbP,hbQ⟩ := transport_open_infinity_pair X Y eq sur _ _ hb
  obtain ⟨cP,cQ,hcPQ,hcP,hcQ⟩ := transport_open_affine_pair X Y eq sur _ _ hc
  obtain ⟨dP,dQ,hdPQ,hdP,hdQ⟩ := transport_open_affine_pair X Y eq sur _ _ ht
  filter_upwards [transport_open_coeff hp hq α β hρ ker card dvd aP aQ haPQ,
    transport_open_coeff hp hq α β hρ ker card dvd bP bQ hbPQ,
    transport_open_coeff hp hq α β hρ ker card dvd cP cQ hcPQ,
    transport_open_coeff hp hq α β hρ ker card dvd dP dQ hdPQ] with m am bm cm dm R _ π
  letI : Algebra O R := (π.comp α).toAlgebra
  letI : Algebra S R := (π.comp β).toAlgebra
  refine ⟨map (π.comp α) aP,map (π.comp β) aQ,
    map (π.comp α) bP,map (π.comp β) bQ,
    map (π.comp α) cP,map (π.comp β) cQ,
    map (π.comp α) dP,map (π.comp β) dQ,
    am π,?_,?_,bm π,?_,?_,cm π,?_,?_,dm π,?_,?_⟩
  · exact (transport_plane_infinity_base R X aP).symm.trans
      ((congrArg (traceCurveExtension X R).infinity haP).trans (traceCurveExtension X R).z)
  · exact (transport_plane_infinity_base R Y aQ).symm.trans
      ((congrArg (traceCurveExtension Y R).infinity haQ).trans (traceCurveExtension Y R).z)
  · exact (transport_plane_infinity_base R X bP).symm.trans
      ((congrArg (traceCurveExtension X R).infinity hbP))
  · exact (transport_plane_infinity_base R Y bQ).symm.trans
      ((congrArg (traceCurveExtension Y R).infinity hbQ))
  · exact (transport_plane_affine_base R X cP).symm.trans
      ((congrArg (traceCurveExtension X R).affine hcP))
  · exact (transport_plane_affine_base R Y cQ).symm.trans
      ((congrArg (traceCurveExtension Y R).affine hcQ))
  · exact (transport_plane_affine_base R X dP).symm.trans
      ((congrArg (traceCurveExtension X R).affine hdP))
  · exact (transport_plane_affine_base R Y dQ).symm.trans
      ((congrArg (traceCurveExtension Y R).affine hdQ))
#print axioms transport_open_eventual
end Q484.Crystal
