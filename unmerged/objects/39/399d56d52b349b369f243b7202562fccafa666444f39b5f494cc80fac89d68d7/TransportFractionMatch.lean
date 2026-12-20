import Q484.CrystalFull.TransportFractionZero
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R S k B C U V W : Type u} [CommRing R] [CommRing S] [CommRing k]
  [CommRing B] [CommRing C] [CommRing U] [CommRing V] [CommRing W]
  [Algebra B U] [Algebra C V]
theorem transport_fraction_match (ρ : R →+* k) (ι : S →+* R)
    (a : MvPolynomial (Fin 2) R →+* B) (b : MvPolynomial (Fin 2) S →+* W)
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) S)
    (hD : map ρ D = map ρ (map ι E)) (e : C)
    [IsLocalization.Away (a D) U] [IsLocalization.Away e V]
    (f : B →+* C) (g : U →+* V) (j : W →+* V)
    (hd : f (a D) = e) (hc : ∀ x, g (algebraMap B U x) = algebraMap C V (f x))
    (he : j (b E) = algebraMap C V e)
    (hp : ∀ P, j (b P) = algebraMap C V (f (a (map ι P))))
    (ker : ∀ z, f z = 0 → ∃ Q, a Q = z ∧ map ρ Q = 0)
    (t : U) (w : W) (ht : g t = j w)
    (m : ℕ) (P : MvPolynomial (Fin 2) S) (hw : w * b E ^ m = b P) :
    ∃ (n : ℕ) (Q : MvPolynomial (Fin 2) R) (T : MvPolynomial (Fin 2) S),
      map ρ Q = map ρ (map ι T) ∧ map ρ (D^n) = map ρ (map ι (E^n)) ∧
      t * algebraMap B U (a (D^n)) = algebraMap B U (a Q) ∧ w * b (E^n) = b T := by
  have hz : g (t * algebraMap B U (a D ^ m) - algebraMap B U (a (map ι P))) = 0 := by
    rw [map_sub,map_mul,ht,hc,hc,map_pow,hd,map_pow,← he,← hp,← map_pow,← map_mul,hw,sub_self]
  obtain ⟨n,z,hz',hf⟩ := transport_fraction_zero (a D) e f g hd hc _ hz
  obtain ⟨Q,hQ,h0⟩ := ker z hf
  refine ⟨m+n,map ι P * D^n + Q,P * E^n,?_,?_,?_,?_⟩
  · simp only [map_add,map_mul,map_pow,h0,add_zero,hD]
  · simp only [map_pow,hD]
  · rw [sub_mul,← hQ] at hz'
    rw [map_pow,pow_add,map_mul,← mul_assoc,map_add,map_mul,map_pow,map_add,map_mul]
    simpa only [map_pow] using sub_eq_iff_eq_add'.mp hz'
  · rw [map_pow,pow_add,← mul_assoc,hw,map_mul,map_pow]
#print axioms transport_fraction_match
end Q484.Crystal
