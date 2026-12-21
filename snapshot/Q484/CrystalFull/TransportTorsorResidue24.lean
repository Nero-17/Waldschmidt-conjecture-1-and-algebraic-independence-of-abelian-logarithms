import Q484.Crystal.ExceptionNeroFirstResidueSelection
import Q484.Crystal.ExceptionNeroFirstFourSame
import Q484.CrystalFull.TransportTorsorEval24

namespace Q484.Crystal
open MvPolynomial NeroFirstCopy
universe u
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true

theorem transport_torsor_residue24 {O F G : Type u} [CommRing O] [Field F] [Field G]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (π : O →+* F) (sur : Function.Surjective π) (j : F →+* G)
    (s : Finset O) (ζ : F) (v : Fin 4 → MvPolynomial (Fin 2) F) :
    ∃ k : Subfield G, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp π) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (j.comp π) k) ∧ j ζ ∈ k ∧
      ∃ T : Fin 4 → MvPolynomial (Fin 2) k,
      (∀ i, MvPolynomial.map j (v i) = MvPolynomial.map k.subtype (T i)) ∧
      ∀ {S : Type u} [CommRing S] [Algebra S k],
      Function.Surjective (algebraMap S k) →
      ∀ (A : WeierstrassCurve.Affine S) [A.IsElliptic]
        (b : pdInfinityRing A) (e d : A.CoordinateRing),
      (let W := A.map (algebraMap S k)
       eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (T 0) = traceFrobZ W ∧
       eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (T 1) =
         (traceCurveExtension A k).infinity b ∧
       eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (T 2) =
         traceFrobY W * (traceCurveExtension A k).affine e ∧
       eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (T 3) =
         (traceCurveExtension A k).affine d) →
      ∃ P : Fin 4 → MvPolynomial (Fin 2) S,
        (∀ i, MvPolynomial.map (algebraMap S k) (P i) = T i) ∧
        ∀ {B : Type u} [CommRing B] (f : S →+* B) (red : B →+* G),
        (∀ x, k.subtype (algebraMap S k x) = red (f x)) →
        (∀ i, MvPolynomial.map red (MvPolynomial.map f (P i)) = MvPolynomial.map j (v i)) ∧
        ∀ {R : Type u} [CommRing R] (ρ : B →+* R),
          letI : Algebra S R := (ρ.comp f).toAlgebra
          let W := A.map (algebraMap S R)
          eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
            (MvPolynomial.map ρ (MvPolynomial.map f (P 0))) = traceFrobZ W ∧
          eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
            (MvPolynomial.map ρ (MvPolynomial.map f (P 1))) = (traceCurveExtension A R).infinity b ∧
          eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
            (MvPolynomial.map ρ (MvPolynomial.map f (P 2))) =
              traceFrobY W * (traceCurveExtension A R).affine e ∧
          eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W]
            (MvPolynomial.map ρ (MvPolynomial.map f (P 3))) = (traceCurveExtension A R).affine d := by
  obtain ⟨k,fin,onto,hs,hζ,T,hT⟩ := firstResidueSelection (p:=p) π sur j s ζ v
  refine ⟨k,fin,onto,hs,hζ,T,hT,?_⟩
  intro S _ _ hs' A _ b e d h
  obtain ⟨P,hP,ev⟩ := firstFourSame hs' (fun _ : Unit => A) (fun _ => b)
    (fun _ => e) (fun _ => d) T (fun _ => h)
  refine ⟨P (),hP (),?_⟩
  intro B _ f red compat
  constructor
  · intro i
    have eq : red.comp f = k.subtype.comp (algebraMap S k) :=
      RingHom.ext fun x => (compat x).symm
    rw [MvPolynomial.map_map,eq,← MvPolynomial.map_map,hP,hT]
  · intro R _ ρ
    letI : Algebra S R := (ρ.comp f).toAlgebra
    exact transport_torsor_eval24 A b e d (P ()) f ρ (ev () R)

#print axioms transport_torsor_residue24
end Q484.Crystal
