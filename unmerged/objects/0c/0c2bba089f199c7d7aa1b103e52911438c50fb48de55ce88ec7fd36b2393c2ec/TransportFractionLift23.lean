import Q484.CrystalFull.TransportPowerKillModPair

namespace Q484.Crystal
open MvPolynomial
universe u

theorem transportFractionLift23 {R U V B : Type u} [CommRing R] [CommRing U]
    [CommRing V] [CommRing B] [Algebra R U] [Algebra R V] [Algebra R B]
    {I : Ideal R} {q : ℕ} (s t : Fin 2 → U) (s' : Fin 2 → V) (x y : B)
    (L : B →ₐ[R] V ⧸ I.map (algebraMap R V))
    (P D P' D' : Fin 2 → MvPolynomial (Fin 2) R)
    (hp : ∀ i j, (P' i).coeff j - ((P i).coeff j)^q ∈ I)
    (hd : ∀ i j, (D' i).coeff j - ((D i).coeff j)^q ∈ I)
    (hu : ∀ i, t i * eval₂ (algebraMap R U) s (D i) = eval₂ (algebraMap R U) s (P i))
    (hv : ∀ i, ![L x,L y] i * Ideal.Quotient.mk (I.map (algebraMap R V))
      (eval₂ (algebraMap R V) s' (D' i)) =
      Ideal.Quotient.mk (I.map (algebraMap R V)) (eval₂ (algebraMap R V) s' (P' i)))
    (unit : ∀ i, IsUnit (eval₂ (algebraMap R U) s (D i)))
    (w : B →ₐ[R] V) (hw : (Ideal.Quotient.mkₐ R _).comp w = L) :
    TransportChartFractions' I q s t s' ![w x,w y] := by
  refine ⟨P,D,P',D',hp,hd,hu,?_,unit⟩
  intro i
  apply Ideal.Quotient.eq.mp
  rw [map_mul]
  rw [← hw] at hv
  have eq : Ideal.Quotient.mk (I.map (algebraMap R V)) (![w x,w y] i) =
      ![((Ideal.Quotient.mkₐ R (I.map (algebraMap R V))).comp w) x,
        ((Ideal.Quotient.mkₐ R (I.map (algebraMap R V))).comp w) y] i := by
    fin_cases i <;> rfl
  rw [eq]
  exact hv i

#print axioms transportFractionLift23
end Q484.Crystal
