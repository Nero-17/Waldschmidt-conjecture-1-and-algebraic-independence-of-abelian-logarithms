import Q484.CrystalFull.TransportTorsorResidueLayer23
namespace Q484.CrystalFull
open MvPolynomial
universe u

theorem torsorFractionSpecial23 {R U V B : Type u} [CommRing R] [CommRing U]
    [CommRing V] [CommRing B] [Algebra R U] [Algebra R V] [Algebra R B]
    {O k T : Type*} [CommRing O] [CommRing k] [CommRing T] [Algebra k T]
    (I : Ideal R) (q : ℕ) (s t : Fin 2 → U) (s' : Fin 2 → V) (x y : B)
    (L : B →ₐ[R] V ⧸ I.map (algebraMap R V))
    (π : O →+* k) (f : O →+* R) (b : T →+* V ⧸ I.map (algebraMap R V))
    (i₀ o₀ : Fin 2 → T)
    (hc : ∀ a, b (algebraMap k T (π a)) =
      Ideal.Quotient.mk (I.map (algebraMap R V)) (algebraMap R V (f a)))
    (hi : ∀ a, b (i₀ a) = Ideal.Quotient.mk (I.map (algebraMap R V)) (s' a))
    (ho : ∀ a, b (o₀ a) = ![L x,L y] a)
    (P D : Fin 2 → MvPolynomial (Fin 2) R)
    (P₀ D₀ : Fin 2 → MvPolynomial (Fin 2) O)
    (hp : ∀ i j, (map f (P₀ i)).coeff j - ((P i).coeff j)^q ∈ I)
    (hd : ∀ i j, (map f (D₀ i)).coeff j - ((D i).coeff j)^q ∈ I)
    (hu : ∀ i, t i * eval₂ (algebraMap R U) s (D i) = eval₂ (algebraMap R U) s (P i))
    (hv : ∀ i, o₀ i * eval₂ (algebraMap k T) i₀ (map π (D₀ i)) =
      eval₂ (algebraMap k T) i₀ (map π (P₀ i)))
    (unit : ∀ i, IsUnit (eval₂ (algebraMap R U) s (D i))) :
    transportResidueFraction23 I q s t s' x y L := by
  let z := Ideal.Quotient.mk (I.map (algebraMap R V))
  have he : b.comp ((eval₂Hom (algebraMap k T) i₀).comp (map π)) =
      z.comp ((eval₂Hom (algebraMap R V) s').comp (map f)) := by
    ext a
    · simpa [z] using hc a
    · simpa [z] using hi a
  have h (p : MvPolynomial (Fin 2) O) :
      b (eval₂ (algebraMap k T) i₀ (map π p)) =
      z (eval₂ (algebraMap R V) s' (map f p)) := DFunLike.congr_fun he p
  refine ⟨P,D,fun i => map f (P₀ i),fun i => map f (D₀ i),hp,hd,hu,?_,unit⟩
  intro i
  have hi' := congrArg b (hv i)
  rw [map_mul,ho,h,h] at hi'
  exact hi'

#print axioms torsorFractionSpecial23
end Q484.CrystalFull
