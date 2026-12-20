import Q484.SignedFull.DirectPsiRawJetRecv
import Q484.SignedFull.DirectPsiRawFlow
import Q484.SignedFull.DirectPsiRawFlowClear
namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.Smooth Q484.HeightGrid NumberField MvPolynomial
open scoped Classical NumberField
variable {V F K R : Type} [Field F] [NumberField F] [Field K] [CommRing R] [Algebra K R]
    [Algebra K F] [Fintype V] {d b J : ℕ} {I B : Ideal (𝓞 F)}
set_option maxHeartbeats 1800000

theorem psiRawFlow_map (x : V → R) (D : Fin d → Derivation K R R)
    (W : Fin d → V → MvPolynomial V K) (hw : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →+* F) (he : ∀ z : K, ev (algebraMap K R z) = algebraMap K F z)
    (j : V) (k : Fin d → ℕ) :
    algebraicJet (fun i => D i) ev (x j) k =
      algebraicJet (fun l p => ∑ i, MvPolynomial.map (algebraMap K F) (W l i) * pderiv i p)
        (eval (ev ∘ x)) (X j) k := by
  let φ := algebraMap K F
  have heq : ev.comp (aeval x : MvPolynomial V K →ₐ[K] R).toRingHom =
      (eval (ev ∘ x)).comp (MvPolynomial.map φ) := by
    ext <;> simp [φ,he]
  have hpartial (i : V) (p : MvPolynomial V K) :
      MvPolynomial.map φ (pderiv i p) = pderiv i (MvPolynomial.map φ p) := by
    rw [p.as_sum]
    simp only [map_sum,pderiv_monomial,map_monomial,map_mul,map_natCast]
  have hword {n : ℕ} (a : Fin n → Fin d) (p : MvPolynomial V K) :
      MvPolynomial.map φ (wordDeriv (fun l q => ∑ i, W l i * pderiv i q) a p) =
        wordDeriv (fun l q => ∑ i, MvPolynomial.map φ (W l i) * pderiv i q) a
          (MvPolynomial.map φ p) := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => rw [wordDeriv,wordDeriv,ih]; simp only [map_sum,map_mul,hpartial]
  have h {n : ℕ} (a : Fin n → Fin d) :
      ev (wordDeriv (fun i => D i) a (x j)) =
        eval (ev ∘ x) (wordDeriv (fun l p => ∑ i, MvPolynomial.map φ (W l i) * pderiv i p) a (X j)) := by
    have h₁ := flowLift_word x D W (fun i t => (hw i t).symm) a (X j)
    rw [aeval_X] at h₁
    rw [h₁]
    have h₂ := DFunLike.congr_fun heq (wordDeriv (fun l q => ∑ i, W l i * pderiv i q) a (X j))
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hword,map_X] at h₂
    exact h₂
  simp only [algebraicJet,wordCoefficient,h,φ]

theorem psiRawFlow_jetClear (x : V → R) (D : Fin d → Derivation K R R)
    (W : Fin d → V → MvPolynomial V K) (hw : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →+* F) (he : ∀ z : K, ev (algebraMap K R z) = algebraMap K F z)
    (hb : ∀ i j, (W i j).totalDegree ≤ b)
    (hc : ∀ i j m, IdealClears B (algebraMap K F ((W i j).coeff m)))
    (hx : ∀ i, IdealClears I (ev (x i))) (j : V) :
    JetClears (I*(I^b*B)) (I*(I^b*B)) 1 J (algebraicJet (fun i => D i) ev (x j)) := by
  apply algebraicJet_clears_direct
  intro n _ a
  refine (psiRawFlowWord x D W hw ev he hb hc hx j a).restrict ?_
  exact mul_le_mul' Ideal.mul_le_left (pow_le_pow_left' Ideal.mul_le_right _)

#print axioms psiRawFlow_map
#print axioms psiRawFlow_jetClear
end Q484.Signed.Direct
