import Q484.CrystalFull.TransportFractionNatural
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R S k B C U V W : Type u} [CommRing R] [CommRing S] [CommRing k]
  [CommRing B] [CommRing C] [CommRing U] [CommRing V] [CommRing W]
  [Algebra B U] [Algebra C V]
theorem transport_fraction_match_split24 (ρ : R →+* k) (ε : S →+* k) (sur : Function.Surjective ρ)
    (a : MvPolynomial (Fin 2) R →+* B) (b : MvPolynomial (Fin 2) S →+* W)
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) S)
    (hD : map ρ D = map ε E) (e : C)
    [IsLocalization.Away (a D) U] [IsLocalization.Away e V]
    (f : B →+* C) (g : U →+* V) (j : W →+* V)
    (hd : f (a D) = e) (hc : ∀ x, g (algebraMap B U x) = algebraMap C V (f x))
    (he : j (b E) = algebraMap C V e)
    (hp : ∀ P Q, map ρ Q = map ε P → j (b P) = algebraMap C V (f (a Q)))
    (ker : ∀ z, f z = 0 → ∃ Q, a Q = z ∧ map ρ Q = 0)
    (t : U) (w : W) (ht : g t = j w)
    (m : ℕ) (P : MvPolynomial (Fin 2) S) (hw : w * b E ^ m = b P) :
    ∃ (n : ℕ) (Q : MvPolynomial (Fin 2) R) (T : MvPolynomial (Fin 2) S),
      map ρ Q = map ε T ∧ map ρ (D^n) = map ε (E^n) ∧
      t * algebraMap B U (a (D^n)) = algebraMap B U (a Q) ∧ w * b (E^n) = b T := by
  obtain ⟨P₀,hP₀⟩ := MvPolynomial.map_surjective ρ sur (map ε P)
  have hz : g (t * algebraMap B U (a D ^ m) - algebraMap B U (a (P₀))) = 0 := by
    rw [map_sub,map_mul,ht,hc,hc,map_pow,hd,map_pow,← he,← hp P P₀ hP₀,← map_pow,← map_mul,hw,sub_self]
  obtain ⟨n,z,hz',hf⟩ := transport_fraction_zero (a D) e f g hd hc _ hz
  obtain ⟨Q,hQ,h0⟩ := ker z hf
  refine ⟨m+n,P₀ * D^n + Q,P * E^n,?_,?_,?_,?_⟩
  · simp only [map_add,map_mul,map_pow,h0,add_zero,hD,hP₀]
  · simp only [map_pow,hD]
  · rw [sub_mul,← hQ] at hz'
    rw [map_pow,pow_add,map_mul,← mul_assoc,map_add,map_mul,map_pow,map_add,map_mul]
    simpa only [map_pow] using sub_eq_iff_eq_add'.mp hz'
  · rw [map_pow,pow_add,← mul_assoc,hw,map_mul,map_pow]
#print axioms transport_fraction_match_split24

variable {A : Type u} [CommRing A] [Algebra A W]
theorem transport_fraction_charts_split24 (ρ : R →+* k) (ε : S →+* k) (sur : Function.Surjective ρ)
    (a : MvPolynomial (Fin 2) R →+* B) (b : MvPolynomial (Fin 2) S →+* A)
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) S)
    (hD : map ρ D = map ε E) (e : C)
    [IsLocalization.Away (a D) U] [IsLocalization.Away e V]
    (f : B →+* C) (g : U →+* V) (j : W →+* V)
    (hd : f (a D) = e) (hc : ∀ x, g (algebraMap B U x) = algebraMap C V (f x))
    [IsLocalization.Away (b E) W] (gen : Function.Surjective b)
    (he : j (algebraMap A W (b E)) = algebraMap C V e)
    (hp : ∀ P Q, map ρ Q = map ε P → j (algebraMap A W (b P)) = algebraMap C V (f (a Q)))
    (ker : ∀ z, f z = 0 → ∃ Q, a Q = z ∧ map ρ Q = 0)
    (t : Fin 2 → U) (w : Fin 2 → W) (ht : ∀ i, g (t i) = j (w i)) :
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) S),
      (∀ i, map ρ (P i) = map ε (T i)) ∧ (∀ i, map ρ (D₀ i) = map ε (E₀ i)) ∧
      (∀ i, t i * algebraMap B U (a (D₀ i)) = algebraMap B U (a (P i))) ∧
      (∀ i, w i * algebraMap A W (b (E₀ i)) = algebraMap A W (b (T i))) ∧
      (∀ i, IsUnit (algebraMap B U (a (D₀ i)))) := by
  let b' := (algebraMap A W).comp b
  have h (i : Fin 2) : ∃ (m : ℕ) (P : MvPolynomial (Fin 2) S), w i * b' E ^ m = b' P := by
    obtain ⟨⟨z,⟨_,m,rfl⟩⟩,hz⟩ := IsLocalization.surj (Submonoid.powers (b E)) (w i)
    obtain ⟨P,rfl⟩ := gen z
    refine ⟨m,P,?_⟩
    change w i * (algebraMap A W (b E)) ^ m = algebraMap A W (b P)
    rw [← map_pow]
    exact hz
  choose m P hm using h
  choose n Q T h₁ h₂ h₃ h₄ using fun i =>
    transport_fraction_match_split24 ρ ε sur a b' D E hD e f g j hd hc he hp ker (t i) (w i) (ht i) (m i) (P i) (hm i)
  refine ⟨Q,fun i => D ^ n i,T,fun i => E ^ n i,h₁,h₂,h₃,h₄,?_⟩
  intro i
  rw [map_pow,map_pow]
  exact (IsLocalization.map_units U (⟨a D,Submonoid.mem_powers _⟩ : Submonoid.powers (a D))).pow _
#print axioms transport_fraction_charts_split24

theorem transport_fraction_natural_split24 (ρ : R →+* k) (ε : S →+* k) (sur : Function.Surjective ρ)
    (a : MvPolynomial (Fin 2) R →+* B) (b : MvPolynomial (Fin 2) S →+* A)
    (c : MvPolynomial (Fin 2) k →+* C)
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) S)
    (hD : map ρ D = map ε E)
    [IsLocalization.Away (a D) U] [IsLocalization.Away (c (map ρ D)) V]
    [IsLocalization.Away (b E) W]
    (f : B →+* C) (l : A →+* C)
    (hf : ∀ p, f (a p) = c (map ρ p))
    (hl : ∀ p, l (b p) = c (map ε p))
    (gen : Function.Surjective b)
    (ker : ∀ z, f z = 0 → ∃ Q, a Q = z ∧ map ρ Q = 0) :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap B U (a p)) = algebraMap C V (c (map ρ p))) ∧
      (∀ p, j (algebraMap A W (b p)) = algebraMap C V (c (map ε p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) S),
      (∀ i, map ρ (P i) = map ε (T i)) ∧ (∀ i, map ρ (D₀ i) = map ε (E₀ i)) ∧
      (∀ i, t i * algebraMap B U (a (D₀ i)) = algebraMap B U (a (P i))) ∧
      (∀ i, w i * algebraMap A W (b (E₀ i)) = algebraMap A W (b (T i))) ∧
      (∀ i, IsUnit (algebraMap B U (a (D₀ i)))) := by
  have hv := IsLocalization.map_units V
    (⟨c (map ρ D),Submonoid.mem_powers _⟩ : Submonoid.powers (c (map ρ D)))
  have hu : IsUnit (((algebraMap C V).comp f) (a D)) := by
    rw [RingHom.comp_apply,hf]; exact hv
  have hw : IsUnit (((algebraMap C V).comp l) (b E)) := by
    rw [RingHom.comp_apply,hl,← hD]; exact hv
  let g : U →+* V := IsLocalization.Away.lift (a D) hu
  let j : W →+* V := IsLocalization.Away.lift (b E) hw
  have hg (x) : g (algebraMap B U x) = algebraMap C V (f x) :=
    IsLocalization.Away.lift_eq (a D) (S:=U) (g:=(algebraMap C V).comp f) hu x
  have hj (x) : j (algebraMap A W x) = algebraMap C V (l x) :=
    IsLocalization.Away.lift_eq (b E) (S:=W) (g:=(algebraMap C V).comp l) hw x
  refine ⟨g,j,fun p => by rw [hg,hf],fun p => by rw [hj,hl],?_⟩
  exact transport_fraction_charts_split24 ρ ε sur a b D E hD _ f g j (hf D) hg gen
    (by rw [hj,hl,← hD]) (fun p Q eq => by rw [hj,hl,hf,eq]) ker
#print axioms transport_fraction_natural_split24
end Q484.Crystal

namespace Q484.Crystal
open MvPolynomial
universe u
variable {R S k U V W : Type u} [CommRing R] [CommRing S] [CommRing k]
  [CommRing U] [CommRing V] [CommRing W]
  [Algebra S k] [Algebra R k]
set_option maxHeartbeats 1800000

theorem transport_fraction_affine_split24
    (X : WeierstrassCurve.Affine R) (Y : WeierstrassCurve.Affine S)
    (eq : Y.map (algebraMap S k) = X.map (algebraMap R k))
    (sur : Function.Surjective (algebraMap R k))
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) S)
    (hD : map (algebraMap R k) D = map (algebraMap S k) E)
    [Algebra (WeierstrassCurve.Affine.CoordinateRing X) U] [Algebra (WeierstrassCurve.Affine.CoordinateRing Y) W] [Algebra (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k))) V]
    [IsLocalization.Away ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) D) U]
    [IsLocalization.Away ((eval₂Hom (algebraMap S (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) E) W]
    [IsLocalization.Away ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) (map (algebraMap R k) D)) V] :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) (map (algebraMap R k) p))) ∧
      (∀ p, j (algebraMap (WeierstrassCurve.Affine.CoordinateRing Y) W ((eval₂Hom (algebraMap S (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) p)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k))) V ((eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) (map (algebraMap S k) p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) S),
      (∀ i, map (algebraMap R k) (P i) = map (algebraMap S k) (T i)) ∧ (∀ i, map (algebraMap R k) (D₀ i) = map (algebraMap S k) (E₀ i)) ∧
      (∀ i, t i * algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (D₀ i)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (P i))) ∧
      (∀ i, w i * algebraMap (WeierstrassCurve.Affine.CoordinateRing Y) W ((eval₂Hom (algebraMap S (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) (E₀ i)) = algebraMap (WeierstrassCurve.Affine.CoordinateRing Y) W ((eval₂Hom (algebraMap S (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) (T i))) ∧
      (∀ i, IsUnit (algebraMap (WeierstrassCurve.Affine.CoordinateRing X) U ((eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (D₀ i)))) := by
  have aux (Z : WeierstrassCurve.Affine k) (hZ : Y.map (algebraMap S k) = Z) :
      ∃ l : (WeierstrassCurve.Affine.CoordinateRing Y) →+* (WeierstrassCurve.Affine.CoordinateRing Z), ∀ p,
        l ((eval₂Hom (algebraMap S (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) p) = (eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing Z)) ![traceFrobX Z,traceFrobY Z]) (map (algebraMap S k) p) := by
    subst Z
    refine ⟨(traceCurveExtension Y k).affine.toRingHom,fun p => ?_⟩
    exact transport_plane_affine_base k Y p
  obtain ⟨l,hl⟩ := aux _ eq
  exact transport_fraction_natural_split24 (algebraMap R k) (algebraMap S k) sur
    (eval₂Hom (algebraMap R (WeierstrassCurve.Affine.CoordinateRing X)) ![traceFrobX X,traceFrobY X]) (eval₂Hom (algebraMap S (WeierstrassCurve.Affine.CoordinateRing Y)) ![traceFrobX Y,traceFrobY Y]) (eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map (algebraMap R k)))) ![traceFrobX (X.map (algebraMap R k)),traceFrobY (X.map (algebraMap R k))]) D E hD
    (traceCurveExtension X k).affine.toRingHom l (transport_plane_affine_base k X)
    hl (transport_plane_affine Y) (transport_plane_affine_kernel X k sur)


#print axioms transport_fraction_affine_split24
end Q484.Crystal
