import Q484.Height.MarkedForms
import Q484.Height.MarkedCriterion
import Q484.Readout.Hom
namespace Q484.Height
open Q484.Crystal Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000

private theorem cleared19 {ι σ : Type} (f : MvPolynomial ι ℚ)
    (D : MvPolynomial σ ℚ) (A : ι → MvPolynomial σ ℚ)
    (y : σ → ℂ) (z : ι → ℂ) (ha : ∀ i, aeval y (A i) = aeval y D * z i) :
    aeval y (∑ d ∈ f.support, C (f.coeff d) * D ^ (f.totalDegree - d.sum (fun _ m => m)) *
      d.prod (fun i m => A i ^ m)) = (aeval y D)^f.totalDegree * aeval z f := by
  have he := congrArg (aeval z : MvPolynomial ι ℚ →ₐ[ℚ] ℂ) f.as_sum
  rw [he,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d.sum (fun _ m => m) ≤ f.totalDegree :=
    Finset.le_sup (f := fun e : ι →₀ ℕ => e.sum (fun _ m => m)) hd
  simp only [map_mul,map_pow,aeval_C,aeval_monomial,Finsupp.prod,map_prod,ha,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  unfold Finsupp.sum at h
  simp only [Finsupp.sum]
  rw [← mul_assoc,mul_assoc (algebraMap ℚ ℂ (f.coeff d)),← pow_add,Nat.sub_add_cancel h]
  ac_rfl

theorem markedForm19 {I J : Type} (f : MvPolynomial (MarkIndex I J) ℚ) (hf : f ≠ 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℂ) (hu : U.det = τ) (ht : τ ≠ 0) :
    ∃ q : MvPolynomial (Col I J) ℚ, q ≠ 0 ∧ q.IsHomogeneous (2*f.totalDegree) ∧
      ∀ m : MarkIndex I J → ℂ, aeval (rawFrame U 1 m) q = τ^f.totalDegree * aeval m f ∧
        ∀ (fst snd : J → I) (e n : ℂ) (v : I → ℂ × ℂ) (z : J → ℂ), n ≠ 0 →
          ∃ u c, aeval (markNormalized fst snd e n U v z u c) q = τ^f.totalDegree * aeval m f := by
  let D := denominator ℚ (ι := I) (κ := J)
  let A := fun i : MarkIndex I J => numerator ℚ (.inl i)
  let q := ∑ d ∈ f.support, C (f.coeff d) * D ^ (f.totalDegree - d.sum (fun _ m => m)) *
      d.prod (fun i m => A i ^ m)
  have ev (m : MarkIndex I J → ℂ) :
      aeval (rawFrame U 1 m) q = τ^f.totalDegree * aeval m f := by
    have e := cleared19 f D A (rawFrame U 1 m) m
      (fun i => frame_num ℚ U 1 m (by simp) (.inl i))
    unfold D at e
    rw [frame_den,hu] at e
    exact e
  refine ⟨q,?_,substitution_homogeneous f _ 2 D A le_rfl (denominator_homogeneous ℚ)
    (fun i => numerator_homogeneous ℚ (.inl i)),?_⟩
  · obtain ⟨a,ha⟩ := Q484.Main.integralAnchor (K := ℂ) f hf
    intro hq
    have h := ev (fun i => (a i : ℂ))
    rw [hq,map_zero] at h
    exact mul_ne_zero (pow_ne_zero _ ht) ha h.symm
  · intro m
    refine ⟨ev m,?_⟩
    intro fst snd e n v z hn
    obtain ⟨u,c,h⟩ := markOrbit_frame fst snd e n U v z hn (hu.trans_ne ht) m
    exact ⟨u,c,by rw [h]; exact ev m⟩
#print axioms markedForm19
end Q484.Height
