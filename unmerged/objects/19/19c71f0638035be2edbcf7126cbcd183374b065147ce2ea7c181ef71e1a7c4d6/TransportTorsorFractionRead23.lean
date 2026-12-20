import Q484.CrystalFull.TransportTorsorResidueLayer23
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial
universe u
theorem torsorFractionRead23 {R U V B : Type u} [CommRing R] [CommRing U]
    [CommRing V] [CommRing B] [Algebra R U] [Algebra R V] [Algebra R B]
    (I : Ideal R) (q : ℕ) (s t : Fin 2 → U) (s' : Fin 2 → V) (x y : B)
    (L : B →ₐ[R] V ⧸ I.map (algebraMap R V))
    (h : ∀ b : Fin 2 → V, (∀ i, ![L x,L y] i = Ideal.Quotient.mk _ (b i)) →
      TransportChartFractions' I q s t s' b) :
    transportResidueFraction23 I q s t s' x y L := by
  choose b hb using fun i : Fin 2 => Ideal.Quotient.mk_surjective (![L x,L y] i)
  obtain ⟨P,D,P',D',hp,hd,hu,hv,unit⟩ := h b (fun i => (hb i).symm)
  refine ⟨P,D,P',D',hp,hd,hu,?_,unit⟩
  intro i
  rw [← hb i,← map_mul]
  exact Ideal.Quotient.eq.mpr (hv i)
#print axioms torsorFractionRead23
end Q484.CrystalFull
