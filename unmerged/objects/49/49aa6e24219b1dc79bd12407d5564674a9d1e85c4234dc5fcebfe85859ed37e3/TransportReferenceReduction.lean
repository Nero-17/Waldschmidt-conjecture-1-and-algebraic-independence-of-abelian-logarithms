import Q484.CrystalFull.TransportReferenceChart
import Q484.CrystalFull.TransportFractionMod
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p r d : ℕ}
variable {O S B A U W k : Type u} [CommRing O] [CommRing S] [CommRing B] [CommRing A]
  [CommRing U] [CommRing W] [Field k] [Finite k]
  [Algebra O B] [Algebra k A] [Algebra B U] [Algebra A W]
  [Algebra O U] [IsScalarTower O B U]
set_option maxHeartbeats 3000000
theorem transport_reference_reduction
    (hp : p.Prime) (hq : 1 < p^r)
    (α : O →+* traceTransportBall K) (ρ : O →+* k)
    (β : S →+* traceTransportBall K) (δ : S →+* k) (sur : Function.Surjective δ)
    (hρ : ∀ x y, ρ x = δ y → ‖(α x : K) - (β y : K)‖ < 1)
    (ker : RingHom.ker δ = Ideal.span {(p:S)}) (card : Nat.card k = p^d) (dvd : d ∣ r)
    (s : Fin 2 → B) (s' : Fin 2 → A) (t : Fin 2 → U) (w : Fin 2 → W)
    (d₀ : B) (e : A) [IsLocalization.Away d₀ U] [IsLocalization.Away e W]
    (f : B →+* A) (g : U →+* W)
    (hO : Function.Surjective ρ) (hd : f d₀ = e)
    (hg : ∀ z, g (algebraMap B U z) = algebraMap A W (f z))
    (ht : ∀ i, g (t i) = w i)
    (hf : ∀ P, f (eval₂Hom (algebraMap O B) s P) =
      eval₂Hom (algebraMap k A) s' (map ρ P))
    (gen : Function.Surjective (eval₂Hom (algebraMap O B) s))
    (gen' : Function.Surjective (eval₂Hom (algebraMap k A) s'))
    (zero : ∀ z, f z = 0 → ∃ Q, eval₂Hom (algebraMap O B) s Q = z ∧ map ρ Q = 0) :
    ∀ᶠ m : ℕ in atTop, TransportReferenceChart p (r*m) α β δ s s' t w := by
  let a := eval₂Hom (algebraMap O B) s
  let b := (eval₂Hom (algebraMap k A) s').comp (MvPolynomial.map ρ)
  obtain ⟨D,hD⟩ := gen d₀
  have hE : b D = e := (hf D).symm.trans ((congrArg f hD).trans hd)
  letI : IsLocalization.Away (a D) U := by unfold a; rw [hD]; infer_instance
  letI : IsLocalization.Away (b D) W := by rw [hE]; infer_instance
  have idm (P : MvPolynomial (Fin 2) O) : map (RingHom.id O) P = P := by
    ext i; rw [coeff_map]; rfl
  have hP (P) : RingHom.id W (algebraMap A W (b P)) =
      algebraMap A W (f (a (map (RingHom.id O) P))) := by
    rw [idm]; exact congrArg (algebraMap A W) (hf P).symm
  obtain ⟨P,D₀,T,E,h₁,h₂,h₃,h₄,h₅⟩ :=
    transport_fraction_charts ρ (RingHom.id O) a b D D (by rw [idm]) e f g (RingHom.id W)
      ((congrArg f hD).trans hd) hg (gen'.comp (MvPolynomial.map_surjective ρ hO))
      (by rw [hE]; rfl) hP zero t w ht
  exact transport_reference_chart hp hq α ρ β δ sur hρ ker card dvd s s' t w
    ⟨P,D₀,fun i => map ρ (T i),fun i => map ρ (E i),
      by simpa only [idm] using h₁,by simpa only [idm] using h₂,h₃,h₄,h₅⟩
#print axioms transport_reference_reduction
end Q484.Crystal
