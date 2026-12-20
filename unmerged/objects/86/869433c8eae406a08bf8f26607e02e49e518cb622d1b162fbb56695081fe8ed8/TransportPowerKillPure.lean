import Q484.CrystalFull.TransportPowerKillRational
import Q484.CrystalFull.TransportLiftSquarePure
namespace Q484.Crystal
universe u
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]

theorem transport_pure_realized_principal
    (f : B →ₐ[R] U) (g : C →ₐ[R] V) (h : T →ₐ[R] S)
    (hf : ∀ x, h (algebraMap B T x) = algebraMap U S (f x))
    (hg : ∀ x, h (algebraMap C T x) = algebraMap V S (g x))
    {I : Ideal R} (d : DividedPowers I) (m : R) (hm : I = Ideal.span {m})
    {N : ℕ} (pos : 0 < N) (hn : (N:R) = 0) :
    (transportPureCover f g h hf hg).realized d N := by
  obtain ⟨e,pd⟩ := principalPD_exists d m hm (algebraMap R S) rfl
  have hs : (N:S) = 0 := by rw [← map_natCast (algebraMap R S),hn,map_zero]
  exact transport_pure_realized f g h hf hg d e pos hs rfl pd

open MvPolynomial
theorem transport_power_kill_mod_fraction {σ : Type*} {p r : ℕ} [Fact p.Prime]
    (I : Ideal R) (hp : (p:R) ∈ I)
    (a b : σ → U) (P D P' D' : MvPolynomial σ R)
    (hP : ∀ j, P'.coeff j - (P.coeff j)^(p^r) ∈ I)
    (hD : ∀ j, D'.coeff j - (D.coeff j)^(p^r) ∈ I)
    (hv : ∀ i, b i - a i^(p^r) ∈ I.map (algebraMap R U))
    (x y : U)
    (hx : x * eval₂ (algebraMap R U) a D = eval₂ (algebraMap R U) a P)
    (hy : y * eval₂ (algebraMap R U) b D' = eval₂ (algebraMap R U) b P')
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
      have he := CharP.ringChar_of_prime_eq_zero (U ⧸ J) (Fact.out : p.Prime) hπ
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
    · rw [← ev,← ev,← map_mul,hy]
    · rw [← ev]
      exact hd.map π
  · exact (not_nontrivial_iff_subsingleton.mp ht).elim _ _

#print axioms transport_pure_realized_principal
#print axioms transport_power_kill_mod_fraction
end Q484.Crystal




