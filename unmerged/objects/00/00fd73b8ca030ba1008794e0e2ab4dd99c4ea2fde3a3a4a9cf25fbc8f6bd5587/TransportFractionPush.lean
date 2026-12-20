import Q484.CrystalFull.TransportFractionCharts
namespace Q484.Crystal
open MvPolynomial
universe u
variable {A B C R X : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing X]
  [Algebra A B] [Algebra B C] [Algebra R X]
theorem transport_fraction_push (s : Fin 2 → B) (t : Fin 2 → C)
    (P D : Fin 2 → MvPolynomial (Fin 2) A)
    (h : ∀ i, t i * algebraMap B C (eval₂Hom (algebraMap A B) s (D i)) =
      algebraMap B C (eval₂Hom (algebraMap A B) s (P i)))
    (π : A →+* R) (f : C →+* X)
    (hf : ∀ z, f (algebraMap B C (algebraMap A B z)) = algebraMap R X (π z)) :
    let a := f ∘ algebraMap B C ∘ s
    (∀ i, f (t i) * eval₂ ((algebraMap R X).comp π) a (D i) =
      eval₂ ((algebraMap R X).comp π) a (P i)) ∧
    ((∀ i, IsUnit (algebraMap B C (eval₂Hom (algebraMap A B) s (D i)))) →
      ∀ i, IsUnit (eval₂ ((algebraMap R X).comp π) a (D i))) := by
  have eq : (f.comp (algebraMap B C)).comp (eval₂Hom (algebraMap A B) s) =
      eval₂Hom ((algebraMap R X).comp π) (f ∘ algebraMap B C ∘ s) := by
    ext <;> simp [hf]
  have ev (Q : MvPolynomial (Fin 2) A) :
      eval₂ ((algebraMap R X).comp π) (f ∘ algebraMap B C ∘ s) Q =
        f (algebraMap B C (eval₂Hom (algebraMap A B) s Q)) := DFunLike.congr_fun eq.symm Q
  dsimp only
  constructor
  · intro i
    rw [ev,ev,← map_mul,h]
  · intro hu i
    rw [ev]
    exact (hu i).map f
#print axioms transport_fraction_push
end Q484.Crystal
