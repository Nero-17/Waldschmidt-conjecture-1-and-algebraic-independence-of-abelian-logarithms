import Q484.SingleCrystal.FixedRawSite
import Q484.SignedFull.DirectRightSample
import Q484.Upper.PolyWordDegree
import Q484.Tensor.SlicePair
namespace Q484.SingleCrystal
open Q484.Tensor Q484.Criterion Q484.Smooth Q484.Spectral MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000
variable {V X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
theorem rawDigit {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : V → K) (ops : Z → Matrix X X (MvPolynomial (V) F))
    (A : Z → Matrix X X F) (L : List Z)
    {B δ : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hlen : L.length ≤ n)
    (hop : ∀ z ∈ L, ∀ i j, localPair B δ (σ (A z i j))
      (eval x (MvPolynomial.map σ ((ops z i j)))))
    (i j : X) :
    localPair (B^(n+1)) (δ*B^n) (σ ((L.map A).prod i j))
      (eval x (MvPolynomial.map σ (((L.map ops).prod i j)))) := by
  let φ : MvPolynomial (V) F →+* MvPolynomial (V) K :=
    MvPolynomial.map σ
  have hl : List.Forall₂ (fun (M : Matrix X X K) (P : Matrix X X (MvPolynomial (V) K)) =>
      ∀ i j, localPair B δ (M i j) (eval x (P i j)))
      (L.map fun z => (A z).map σ) (L.map fun z => (ops z).map φ) := by
    clear hlen
    induction L with
    | nil => exact .nil
    | cons z L ih => exact .cons (hop z (by simp)) (ih (fun a ha => hop a (List.mem_cons_of_mem _ ha)))
  have h := localPathBounds ultra _ (1 : Matrix X X (MvPolynomial (V) K))
    _ (1 : Matrix X X K) x (zero_le_one.trans hB) hd hl (fun a b => by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab, localPair, hB, hd, zero_le_one.trans hB]) i j
  rw [Matrix.mul_one, Matrix.mul_one, List.length_map] at h
  change localPair _ _ ((L.map A).prod.map σ i j) (eval x ((L.map ops).prod.map φ i j))
  rw [Q484.Upper.polyWordMap, Q484.Upper.polyWordMap]
  have hp := pow_le_pow_right₀ hB (Nat.succ_le_succ hlen)
  exact ⟨h.1.trans hp,h.2.1.trans hp,h.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hB hlen) hd)⟩

theorem rawLetter {K A : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : V → K) (ops : Z → A → Matrix X X (MvPolynomial (V) F))
    (M : Z → A → Matrix X X F) (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A)
    {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D)
    (hop : ∀ t a, a ∈ S → ∀ i j, localPair D δ (σ (M t a i j))
      (eval x (MvPolynomial.map σ ((ops t a i j)))))
    (t : Z) (i j : X) :
    localPair (B*D) (B*δ) (σ (((∑ a ∈ S, w t a • M t a) + c t) i j))
      (eval x (MvPolynomial.map σ ((((∑ a ∈ S, (C (w t a) : MvPolynomial (V) F) • ops t a) + (c t).map (C : F →+* MvPolynomial (V) F)) i j)))) := by
  have h := stationSum ultra S (fun a => σ (w t a)) (fun a => σ (M t a i j))
    (fun a => MvPolynomial.map σ ((ops t a i j)))
    (σ (c t i j)) x hB hd (hw t) (hc t i j) (fun a ha => hop t a ha i j)
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.map_C, eval_C] at h ⊢
  rw [add_comm, add_comm _ (σ (c t i j))]
  exact h


variable {R : Type} (letters : Z → Matrix X X (MvPolynomial V F))
    (raw : Z → Matrix X X F) (digits : R → ℕ → List Z)
    (weights : R → ℕ → F) (corr : R → Matrix X X F) (T : Finset ℕ)
    (words : W → List R) (out : Matrix Y X F) (input : Matrix X Y F)

noncomputable def rawPoly (r : R) :=
  (∑ j ∈ T, (C (weights r j) : MvPolynomial V F) • ((digits r j).map letters).prod) +
    (corr r).map C

noncomputable def rawOps (r : R) :=
  (∑ j ∈ T, weights r j • ((digits r j).map raw).prod) + corr r

include words out input in
theorem rawDegree {p n d : ℕ} (hletters : ∀ z i j, (letters z i j).totalDegree ≤ d)
    (hdig : ∀ r j, j ∈ T → (digits r j).length ≤ p) (hl : ∀ w, (words w).length ≤ n)
    (a : F) (i : W × Y) (j : Y) :
    ((C a : MvPolynomial V F) * sliceMatrix (rawPoly letters digits weights corr T)
      words (out.map C) (input.map C) i j).totalDegree ≤ (n+2)*(p*d) := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine sliceMatrix_degree_const _ _ _ _ hl ?_ i j
  intro r l k
  simp only [rawPoly,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun u hu => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (Q484.Upper.polyWordDegree letters _ hletters l k).trans (Nat.mul_le_mul_right d (hdig r u hu))

theorem rawSlice {K : Type} [NormedField K] [IsUltrametricDist K] (σ : F →+* K) (x : V → K)
    {p n : ℕ} {H D δ : ℝ} (hH : 1 ≤ H) (hD : 1 ≤ D) (hd : 0 ≤ δ)
    (hdig : ∀ r j, j ∈ T → (digits r j).length ≤ p) (hl : ∀ w, (words w).length ≤ n)
    (hw : ∀ r j, j ∈ T → ‖σ (weights r j)‖ ≤ H)
    (hc : ∀ r i j, ‖σ (corr r i j)‖ ≤ H * D^(p+1))
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ H * D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ H * D^(p+1))
    (hop : ∀ z i j, localPair D δ (σ (raw z i j)) (eval x (MvPolynomial.map σ (letters z i j))))
    (i : W × Y) (j : Y) :
    let B := H * D^(p+1)
    localPair (B^(n+2)) (H*(δ*D^p)*B^(n+1))
      (σ (sliceMatrix (rawOps raw digits weights corr T) words out input i j))
      (eval x (MvPolynomial.map σ (sliceMatrix (rawPoly letters digits weights corr T)
        words (out.map C) (input.map C) i j))) := by
  intro B
  have ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖ := fun _ _ => IsUltrametricDist.norm_add_le_max _ _
  let poly := rawPoly letters digits weights corr T
  let ops := rawOps raw digits weights corr T
  have hmap : (sliceMatrix poly words (out.map C) (input.map C)).map (MvPolynomial.map σ) =
      sliceMatrix (fun z => (poly z).map (MvPolynomial.map σ)) words
        ((out.map σ).map C) ((input.map σ).map C) := by
    rw [sliceMatrix_map]
    congr 1 <;> ext i j : 1 <;> simp
  change localPair _ _ ((sliceMatrix ops words out input).map σ i j)
    (eval x (((sliceMatrix poly words (out.map C) (input.map C)).map (MvPolynomial.map σ)) i j))
  rw [hmap,sliceMatrix_map]
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hD)
  have hp : 0 ≤ H * (δ*D^p) := by positivity
  refine slicePair ultra _ _ words _ _ x hb hp hl ?_ ho hi i j
  intro r l k
  exact rawLetter σ ultra x (fun r u => ((digits r u).map letters).prod)
    (fun r u => ((digits r u).map raw).prod) weights corr T (zero_le_one.trans hH)
    (show 0 ≤ δ*D^p by positivity) hw hc
    (fun r u hu => rawDigit σ ultra x letters raw _ hD hd (hdig r u hu) (fun z _ => hop z)) r l k

#print axioms rawSlice
#print axioms rawDegree
end Q484.SingleCrystal
