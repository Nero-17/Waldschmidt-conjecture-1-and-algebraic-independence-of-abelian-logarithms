import Q484.CrystalFull.TransportFractionMatch
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R S k B C U V W : Type u} [CommRing R] [CommRing S] [CommRing k]
  [CommRing B] [CommRing C] [CommRing U] [CommRing V] [CommRing W]
  [Algebra B U] [Algebra C V]
variable {A : Type u} [CommRing A] [Algebra A W]
theorem transport_fraction_charts (ρ : R →+* k) (ι : S →+* R)
    (a : MvPolynomial (Fin 2) R →+* B) (b : MvPolynomial (Fin 2) S →+* A)
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) S)
    (hD : map ρ D = map ρ (map ι E)) (e : C)
    [IsLocalization.Away (a D) U] [IsLocalization.Away e V]
    (f : B →+* C) (g : U →+* V) (j : W →+* V)
    (hd : f (a D) = e) (hc : ∀ x, g (algebraMap B U x) = algebraMap C V (f x))
    [IsLocalization.Away (b E) W] (gen : Function.Surjective b)
    (he : j (algebraMap A W (b E)) = algebraMap C V e)
    (hp : ∀ P, j (algebraMap A W (b P)) = algebraMap C V (f (a (map ι P))))
    (ker : ∀ z, f z = 0 → ∃ Q, a Q = z ∧ map ρ Q = 0)
    (t : Fin 2 → U) (w : Fin 2 → W) (ht : ∀ i, g (t i) = j (w i)) :
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) S),
      (∀ i, map ρ (P i) = map ρ (map ι (T i))) ∧ (∀ i, map ρ (D₀ i) = map ρ (map ι (E₀ i))) ∧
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
    transport_fraction_match ρ ι a b' D E hD e f g j hd hc he hp ker (t i) (w i) (ht i) (m i) (P i) (hm i)
  refine ⟨Q,fun i => D ^ n i,T,fun i => E ^ n i,h₁,h₂,h₃,h₄,?_⟩
  intro i
  rw [map_pow,map_pow]
  exact (IsLocalization.map_units U (⟨a D,Submonoid.mem_powers _⟩ : Submonoid.powers (a D))).pow _
#print axioms transport_fraction_charts
end Q484.Crystal
