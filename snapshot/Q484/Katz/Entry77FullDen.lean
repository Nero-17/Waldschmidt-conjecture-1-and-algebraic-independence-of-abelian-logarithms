import Q484.Katz.Entry77MarkParam
import Q484.HeightFull.ChosenIdealClear

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.HeightGrid NumberField MvPolynomial
set_option maxHeartbeats 1800000

theorem entry77RatDen {V W : Type} [Fintype W] (P : W → MvPolynomial V ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ (F : Type) [Field F] [NumberField F] (w : W),
      gridIdealClear (Ideal.span {(d : 𝓞 F)}) (MvPolynomial.map (algebraMap ℚ F) (P w)) := by
  classical
  let D := fun w => ∏ m ∈ (P w).support, ((P w).coeff m).den
  let d := ∏ w, D w
  refine ⟨d,Finset.prod_pos (fun w _ => Finset.prod_pos (fun m _ => Rat.den_pos _)),?_⟩
  intro F _ _ w m a ha
  rw [coeff_map]
  by_cases hm : m ∈ (P w).support
  · have dv : ((P w).coeff m).den ∣ d :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j => ((P w).coeff j).den) hm)
        (Finset.dvd_prod_of_mem D (Finset.mem_univ w))
    obtain ⟨r,hr⟩ := dv
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp ha
    let q := (P w).coeff m
    have hq : (q.den : F) * algebraMap ℚ F q = (q.num : F) := by
      simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ F) (Rat.den_mul_eq_num q)
    refine ⟨(q.num : 𝓞 F) * r * t,?_⟩
    rw [ht, hr, Nat.cast_mul, map_mul, map_mul, map_natCast, map_natCast, map_mul, map_mul,
      map_intCast, map_natCast, ← hq]
    ring
  · rw [notMem_support_iff.mp hm,map_zero,mul_zero]
    exact ⟨0,(map_zero _).symm⟩

theorem entry77FullDen {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {n : ℕ} (y : Node I J n) :
    ∃ d : ℕ, 0 < d ∧ ∀ (F : Type) [Field F] [NumberField F]
      (w : Fin (2 * degreeBound q) → Col I J),
      gridIdealClear (Ideal.span {(d : 𝓞 F)}) (MvPolynomial.map (algebraMap ℚ F)
        (entry77FullPoly entry77Idx q (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)) :=
  entry77RatDen (fun w : Fin (2 * degreeBound q) → Col I J =>
    entry77FullPoly entry77Idx q (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w)

#print axioms entry77FullDen
end Q484.Katz
