import Q484.CrystalFull.TransportFractionCharts
import Q484.CrystalFull.TransportPlaneBase
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R k A B C U V W : Type u} [CommRing R] [CommRing k]
  [CommRing B] [CommRing C] [CommRing U] [CommRing V] [CommRing W]
  [CommRing A] [Algebra B U] [Algebra C V] [Algebra A W]

theorem transport_fraction_mod (ρ : R →+* k) (sur : Function.Surjective ρ)
    (a : MvPolynomial (Fin 2) R →+* B) (b : MvPolynomial (Fin 2) k →+* A)
    (c : MvPolynomial (Fin 2) k →+* C)
    (D : MvPolynomial (Fin 2) R) (E : MvPolynomial (Fin 2) k)
    (hD : map ρ D = E)
    [IsLocalization.Away (a D) U] [IsLocalization.Away (c (map ρ D)) V]
    [IsLocalization.Away (b E) W]
    (f : B →+* C) (l : A →+* C)
    (hf : ∀ p, f (a p) = c (map ρ p))
    (hl : ∀ p, l (b p) = c (p))
    (gen : Function.Surjective b)
    (ker : ∀ z, f z = 0 → ∃ Q, a Q = z ∧ map ρ Q = 0) :
    ∃ (g : U →+* V) (j : W →+* V),
      (∀ p, g (algebraMap B U (a p)) = algebraMap C V (c (map ρ p))) ∧
      (∀ p, j (algebraMap A W (b p)) = algebraMap C V (c (p))) ∧
      ∀ (t : Fin 2 → U) (w : Fin 2 → W), (∀ i, g (t i) = j (w i)) →
    ∃ (P D₀ : Fin 2 → MvPolynomial (Fin 2) R) (T E₀ : Fin 2 → MvPolynomial (Fin 2) k),
      (∀ i, map ρ (P i) = (T i)) ∧ (∀ i, map ρ (D₀ i) = map ρ (map ι (E₀ i))) ∧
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
  intro t w ht
  have sm : Function.Surjective (MvPolynomial.map (σ:=Fin 2) ρ) :=
    MvPolynomial.map_surjective ρ sur
  let b' := b.comp (MvPolynomial.map ρ)
  have eb : b' D = b E := by simp [b',hD]
  haveI : IsLocalization.Away (b' D) W := by rw [eb]; infer_instance
  have idm (p : MvPolynomial (Fin 2) R) : map (RingHom.id R) p = p := by
    ext i; rw [coeff_map]; rfl
  have hp (p) : j (algebraMap A W (b' p)) = algebraMap C V (f (a (map (RingHom.id R) p))) := by
    rw [hj,hf,idm]
    simp [b',hl]
  obtain ⟨P,D₀,T,E₀,hp₁,hp₂,ht₁,ht₂,hu'⟩ :=
    transport_fraction_charts ρ (RingHom.id R) a b' D D (by rw [idm]) _ f g j (hf D) hg
      (gen.comp sm) (by rw [eb,hj,hl,← hD]) hp ker t w ht
  exact ⟨P,D₀,fun i => map ρ (T i),fun i => map ρ (E₀ i),
    by simpa only [idm] using hp₁,by simpa only [idm] using hp₂,ht₁,ht₂,hu'⟩
end Q484.Crystal
