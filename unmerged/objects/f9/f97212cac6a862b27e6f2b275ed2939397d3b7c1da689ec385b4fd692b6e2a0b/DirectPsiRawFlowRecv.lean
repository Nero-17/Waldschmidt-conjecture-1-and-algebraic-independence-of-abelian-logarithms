import Q484.SignedFull.DirectPsiRawFlowMap
namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.Smooth Q484.HeightGrid NumberField MvPolynomial
open scoped Classical NumberField
variable {V F K R : Type} [Field F] [NumberField F] [Field K] [CommRing R] [Algebra K R]
    [Algebra K F] [Fintype V] {d b : ℕ}
set_option maxHeartbeats 1800000

theorem psiRawFlow_recv {L : Type} [NormedField L] [IsUltrametricDist L]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L] (σ : F →+* L)
    (x : V → R) (D : Fin d → Derivation K R R)
    (W : Fin d → V → MvPolynomial V K) (hw : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →+* F) (he : ∀ z : K, ev (algebraMap K R z) = algebraMap K F z)
    (hb : ∀ i j, (W i j).totalDegree ≤ b)
    {G B : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hW : ∀ i j m, ‖σ (algebraMap K F ((W i j).coeff m))‖ ≤ Real.exp G)
    (hx : ∀ i, ‖σ (ev (x i))‖ ≤ Real.exp B)
    (j : V) (k : Fin d → ℕ) :
    ‖σ (algebraicJet (fun i => D i) ev (x j) k)‖ *
      Real.exp (-(G + b*B + Real.log q))^(∑ i, k i) ≤ Real.exp B := by
  rw [psiRawFlow_map x D W hw ev he]
  have h := psiRawJetRecv q σ (fun i l => MvPolynomial.map (algebraMap K F) (W i l))
    (X : V → MvPolynomial V F) (ev ∘ x) 1 b 0 G B le_rfl hG hB
    (fun i => by simp) (fun i l => by
      unfold totalDegree
      rw [support_map_of_injective _ (algebraMap K F).injective]
      exact hb i l)
    (fun i m => by rw [coeff_X]; split <;> simp)
    (fun i l m => by rw [coeff_map]; exact hW i l m) hx j k
  simpa only [Nat.cast_one,one_mul,zero_add] using h

theorem psiRawFlow_commonPrice {D B : Ideal (𝓞 F)} (b : ℕ) (hd : D ≠ ⊥) (hb : B ≠ ⊥) :
    D*(D^b*B) ≠ ⊥ ∧ normalizedLogNorm (D*(D^b*B)) =
      normalizedLogNorm B + ((b:ℝ)+1)*normalizedLogNorm D := by
  rw [← mul_assoc,← pow_succ',mul_comm]
  simpa only [Nat.cast_add,Nat.cast_one] using psiRawPrice B D (b+1) hb hd

theorem psiRawFlow_commonOrd (v : FinitePlace F) (D L B : Ideal (𝓞 F)) (b : ℕ)
    (h : emultiplicity v.maximalIdeal.asIdeal D ≤ emultiplicity v.maximalIdeal.asIdeal L) :
    emultiplicity v.maximalIdeal.asIdeal (D*(D^b*B)) ≤
      emultiplicity v.maximalIdeal.asIdeal (L*(L^b*B)) := by
  rw [← mul_assoc,← pow_succ',mul_comm _ B,← mul_assoc L,← pow_succ',mul_comm _ B]
  have ht (j : ℕ) (hj : (j : ℕ∞) ≤ emultiplicity v.maximalIdeal.asIdeal (B*D^(b+1))) :
      (j : ℕ∞) ≤ emultiplicity v.maximalIdeal.asIdeal (B*L^(b+1)) :=
    pow_dvd_iff_le_emultiplicity.mp (Ideal.dvd_iff_le.mpr
      (psiRawOrd v B D L (b+1) h j (Ideal.dvd_iff_le.mp (pow_dvd_iff_le_emultiplicity.mpr hj))))
  generalize emultiplicity v.maximalIdeal.asIdeal (B*L^(b+1)) = z at *
  induction z using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    by_contra! hn
    have ht' := ht (n+1) (by rw [Nat.cast_add,Nat.cast_one]; exact Order.add_one_le_of_lt hn)
    exact Nat.not_succ_le_self n (by exact_mod_cast ht')

#print axioms psiRawFlow_recv
#print axioms psiRawFlow_commonOrd
end Q484.Signed.Direct
