import Q484.CrystalFull.TransportChartFractions
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R U V : Type u} [CommRing R] [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]

theorem transport_power_kill_mod_fraction' {σ : Type*} {p r : ℕ} [Fact p.Prime]
    (I : Ideal R) (hp : (p:R) ∈ I)
    (a b : σ → U) (P D P' D' : MvPolynomial σ R)
    (hP : ∀ j, P'.coeff j - (P.coeff j)^(p^r) ∈ I)
    (hD : ∀ j, D'.coeff j - (D.coeff j)^(p^r) ∈ I)
    (hv : ∀ i, b i - a i^(p^r) ∈ I.map (algebraMap R U))
    (x y : U)
    (hx : x * eval₂ (algebraMap R U) a D = eval₂ (algebraMap R U) a P)
    (hy : y * eval₂ (algebraMap R U) b D' - eval₂ (algebraMap R U) b P' ∈ I.map (algebraMap R U))
    (hd : IsUnit (eval₂ (algebraMap R U) a D)) :
    Ideal.Quotient.mk (I.map (algebraMap R U)) y =
    Ideal.Quotient.mk (I.map (algebraMap R U)) (x^(p^r)) := by
  let J := I.map (algebraMap R U)
  let π := Ideal.Quotient.mk J
  have hπ : (p : U ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J),Ideal.Quotient.eq_zero_iff_mem,← map_natCast (algebraMap R U)]
    exact Ideal.mem_map_of_mem _ hp
  by_cases ht : Nontrivial (U ⧸ J)
  · letI := ht
    letI : CharP (U ⧸ J) p := by
      have he := CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hπ
      rw [← he]
      exact ringChar.charP _
    have ev (z : σ → U) (T : MvPolynomial σ R) :
        π (eval₂ (algebraMap R U) z T) = eval₂ (π.comp (algebraMap R U)) (π ∘ z) T := by
      have e : π.comp (eval₂Hom (algebraMap R U) z) = eval₂Hom (π.comp (algebraMap R U)) (π ∘ z) := by
        ext <;> simp
      exact DFunLike.congr_fun e T
    have push {x y : R} (h : x-y^(p^r) ∈ I) :
        π (algebraMap R U x) = π (algebraMap R U y)^(p^r) := by
      rw [← map_pow,← map_pow]
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ h
    rw [map_pow]
    refine transport_power_kill_fraction_coeff (p:=p) (r:=r)
      (π.comp (algebraMap R U)) (π ∘ a) (π ∘ b) P D P' D'
      (fun j => push (hP j)) (fun j => push (hD j)) ?_ (π x) (π y) ?_ ?_ ?_
    · intro i
      simp only [Function.comp_apply,← map_pow]
      exact Ideal.Quotient.eq.mpr (hv i)
    · rw [← ev,← ev,← map_mul,hx]
    · rw [← ev,← ev,← map_mul]
      exact Ideal.Quotient.eq.mpr hy
    · rw [← ev]
      exact hd.map π
  · exact (not_nontrivial_iff_subsingleton.mp ht).elim _ _


set_option maxHeartbeats 1800000
theorem transport_fraction_pair' {p r : ℕ} [Fact p.Prime]
    (I : Ideal R) (hp : (p:R) ∈ I) (b : V →ₐ[R] U)
    (s t : Fin 2 → U) (s' t' : Fin 2 → V)
    (P D P' D' : Fin 2 → MvPolynomial (Fin 2) R)
    (hP : ∀ i j, (P' i).coeff j - ((P i).coeff j)^(p^r) ∈ I)
    (hD : ∀ i j, (D' i).coeff j - ((D i).coeff j)^(p^r) ∈ I)
    (hx : ∀ i, t i * eval₂ (algebraMap R U) s (D i) = eval₂ (algebraMap R U) s (P i))
    (hy : ∀ i, t' i * eval₂ (algebraMap R V) s' (D' i) - eval₂ (algebraMap R V) s' (P' i) ∈ I.map (algebraMap R V))
    (hd : ∀ i, IsUnit (eval₂ (algebraMap R U) s (D i)))
    (hs : let π := Ideal.Quotient.mk (I.map (algebraMap R U))
          π (b (s' 0)) = π ((s 0)^(p^r)) ∧ π (b (s' 1)) = π ((s 1)^(p^r))) :
    let π := Ideal.Quotient.mk (I.map (algebraMap R U))
    π (b (t' 0)) = π ((t 0)^(p^r)) ∧ π (b (t' 1)) = π ((t 1)^(p^r)) := by
  have ev (T : MvPolynomial (Fin 2) R) :
      b (eval₂ (algebraMap R V) s' T) = eval₂ (algebraMap R U) (b ∘ s') T := by
    have e : b.toRingHom.comp (eval₂Hom (algebraMap R V) s') =
        eval₂Hom (algebraMap R U) (b ∘ s') := by
      ext <;> simp [b.commutes]
    exact DFunLike.congr_fun e T
  have v (i : Fin 2) : (b ∘ s') i - (s i)^(p^r) ∈ I.map (algebraMap R U) := by
    apply Ideal.Quotient.eq.mp
    fin_cases i
    · exact hs.1
    · exact hs.2
  have out (i : Fin 2) := transport_power_kill_mod_fraction' I hp s (b ∘ s') (P i) (D i)
    (P' i) (D' i) (hP i) (hD i) v (t i) (b (t' i)) (hx i)
    (by
      rw [← ev,← ev,← map_mul,← map_sub]
      have h := Ideal.mem_map_of_mem b.toRingHom (hy i)
      rw [Ideal.map_map,show b.toRingHom.comp (algebraMap R V) = algebraMap R U from RingHom.ext b.commutes] at h
      exact h) (hd i)
  exact ⟨out 0,out 1⟩
#print axioms transport_fraction_pair'
set_option maxHeartbeats 7000000
def TransportChartFractions' {R U V : Type u} [CommRing R] [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    (I : Ideal R) (q : ℕ) (s t : Fin 2 → U) (s' t' : Fin 2 → V) : Prop :=
    ∃ P D P' D' : Fin 2 → MvPolynomial (Fin 2) R,
    (∀ i j, (P' i).coeff j - ((P i).coeff j)^q ∈ I) ∧
    (∀ i j, (D' i).coeff j - ((D i).coeff j)^q ∈ I) ∧
    (∀ i, t i * eval₂ (algebraMap R U) s (D i) = eval₂ (algebraMap R U) s (P i)) ∧
    (∀ i, t' i * eval₂ (algebraMap R V) s' (D' i) - eval₂ (algebraMap R V) s' (P' i) ∈ I.map (algebraMap R V)) ∧
    (∀ i, IsUnit (eval₂ (algebraMap R U) s (D i)))

end Q484.Crystal
