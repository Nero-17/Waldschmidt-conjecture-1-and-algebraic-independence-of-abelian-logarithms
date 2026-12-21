import JPackSevenGenerators
import JPackSevenGenericFiber
open Q484.Main
namespace Q484.PackSeven

theorem n7_saturation_power {R : Type} [CommRing R] [IsNoetherianRing R]
    (π : R) (I : Ideal R) :
    ∃ N : ℕ, ∀ x ∈ JPGeoSatIdeal π I, π ^ N * x ∈ I := by
  obtain ⟨k,q,hq,hm⟩ := n7_generators (JPGeoSatIdeal π I)
  have hpow : ∀ i, ∃ n : ℕ, π ^ n * q i ∈ I := fun i => hm i
  choose n hn using hpow
  let N := Finset.univ.sup n
  refine ⟨N,?_⟩
  intro x hx
  rw [← hq] at hx
  change x ∈ Submodule.span R (Set.range q) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
    have h := I.mul_mem_left (π ^ (N - n i)) (hn i)
    rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel hi] at h
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact I.add_mem ha hb
  | smul a b _ hb =>
    rw [smul_eq_mul,mul_left_comm]
    exact I.mul_mem_left a hb

theorem n7_hyperplane_power {R : Type} [CommRing R] [IsNoetherianRing R]
    (π z : R) :
    ∃ N : ℕ, ∀ x ∈ JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z))),
      ∃ b : R, π ^ N * x = z * b := by
  obtain ⟨N,hN⟩ := n7_saturation_power π (Ideal.span (Set.range (fun _ : Unit => z)))
  refine ⟨N,fun x hx => ?_⟩
  have ht := hN x hx
  rw [Set.range_const,Ideal.mem_span_singleton] at ht
  exact ht

end Q484.PackSeven
