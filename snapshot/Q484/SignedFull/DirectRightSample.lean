import Q484.SignedFull.RightSampleSite

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

theorem right_slice_words (ops : Z → Matrix X X (MvPolynomial (MarkParam I J) F)) (words : W → List Z)
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (c : F) (l : W × Y) (k : Y) :
    let D := C c * sliceMatrix ops words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun w => C c * sliceMatrix ops
      words ((out w).map C) (input.map C) l k
    chartWords r id (D) T = T := by
  intro D T
  refine chartWords_same r id _ T ?_
  rw [rename_id,AlgHom.id_apply]
  exact slice_direction r _ words out input c l k

end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

theorem right_digit_receive {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (A : Z → Matrix X X F) (L : List Z)
    {B δ : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hlen : L.length ≤ n)
    (hop : ∀ z ∈ L, ∀ i j, localPair B δ (σ (A z i j))
      (eval x (MvPolynomial.map σ ((ops z i j)))))
    (i j : X) :
    localPair (B^(n+1)) (δ*B^n) (σ ((L.map A).prod i j))
      (eval x (MvPolynomial.map σ (((L.map ops).prod i j)))) := by
  let φ : MvPolynomial (MarkParam I J) F →+* MvPolynomial (MarkParam I J) K :=
    MvPolynomial.map σ
  have hl : List.Forall₂ (fun (M : Matrix X X K) (P : Matrix X X (MvPolynomial (MarkParam I J) K)) =>
      ∀ i j, localPair B δ (M i j) (eval x (P i j)))
      (L.map fun z => (A z).map σ) (L.map fun z => (ops z).map φ) := by
    clear hlen
    induction L with
    | nil => exact .nil
    | cons z L ih => exact .cons (hop z (by simp)) (ih (fun a ha => hop a (List.mem_cons_of_mem _ ha)))
  have h := localPathBounds ultra _ (1 : Matrix X X (MvPolynomial (MarkParam I J) K))
    _ (1 : Matrix X X K) x (zero_le_one.trans hB) hd hl (fun a b => by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab, localPair, hB, hd, zero_le_one.trans hB]) i j
  rw [Matrix.mul_one, Matrix.mul_one, List.length_map] at h
  change localPair _ _ ((L.map A).prod.map σ i j) (eval x ((L.map ops).prod.map φ i j))
  rw [Q484.Upper.polyWordMap, Q484.Upper.polyWordMap]
  have hp := pow_le_pow_right₀ hB (Nat.succ_le_succ hlen)
  exact ⟨h.1.trans hp,h.2.1.trans hp,h.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hB hlen) hd)⟩

end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

theorem right_letter_receive {K A : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → A → Matrix X X (MvPolynomial (MarkParam I J) F))
    (M : Z → A → Matrix X X F) (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A)
    {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D)
    (hop : ∀ t a, a ∈ S → ∀ i j, localPair D δ (σ (M t a i j))
      (eval x (MvPolynomial.map σ ((ops t a i j)))))
    (t : Z) (i j : X) :
    localPair (B*D) (B*δ) (σ (((∑ a ∈ S, w t a • M t a) + c t) i j))
      (eval x (MvPolynomial.map σ ((((∑ a ∈ S, (C (w t a) : MvPolynomial (MarkParam I J) F) • ops t a) + (c t).map (C : F →+* MvPolynomial (MarkParam I J) F)) i j)))) := by
  have h := stationSum ultra S (fun a => σ (w t a)) (fun a => σ (M t a i j))
    (fun a => MvPolynomial.map σ ((ops t a i j)))
    (σ (c t i j)) x hB hd (hw t) (hc t i j) (fun a ha => hop t a ha i j)
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.map_C, eval_C] at h ⊢
  rw [add_comm, add_comm _ (σ (c t i j))]
  exact h

end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

theorem right_receive {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (A : Z → Matrix X X F) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F) (c : F)
    {B δ R : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hc : ‖σ c‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ z i j, localPair B δ (σ (A z i j))
      (eval x (MvPolynomial.map σ ((ops z i j)))))
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ B) (hi : ∀ i j, ‖σ (input i j)‖ ≤ B)
    (l : W × Y) (k : Y) :
    localPair (R*B^(n+2)) (R*(δ*B^(n+1))) (σ (c * sliceMatrix A words out input l k))
      (eval x (MvPolynomial.map σ ((C c * sliceMatrix ops words (out.map C) (input.map C) l k)))) := by
  let poly := ops
  have hmap : (sliceMatrix poly words (out.map C) (input.map C)).map (MvPolynomial.map σ) =
      sliceMatrix (fun z => (poly z).map (MvPolynomial.map σ)) words
        ((out.map σ).map C) ((input.map σ).map C) := by
    rw [sliceMatrix_map]
    congr 1 <;> ext i j : 1 <;> simp
  rw [map_mul, map_mul, MvPolynomial.map_C,
    map_mul, eval_C]
  change localPair _ _ (σ c * (sliceMatrix A words out input).map σ l k)
    (σ c * eval x ((sliceMatrix poly words (out.map C) (input.map C)).map (MvPolynomial.map σ) l k))
  rw [sliceMatrix_map, hmap]
  have h := slicePair ultra (fun z => (A z).map σ) (fun z => (poly z).map (MvPolynomial.map σ))
    words (out.map σ) (input.map σ) x hB hd hlen hop ho hi l k
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]; exact mul_le_mul hc h.1 (norm_nonneg _) ((norm_nonneg _).trans hc)
  · rw [norm_mul]; exact mul_le_mul hc h.2.1 (norm_nonneg _) ((norm_nonneg _).trans hc)
  · rw [← mul_sub, norm_mul]; exact mul_le_mul hc h.2.2 (norm_nonneg _) ((norm_nonneg _).trans hc)

end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

theorem right_path_receive {K A : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (ops : Z → A → Matrix X X (MvPolynomial (MarkParam I J) F))
    (M : Z → A → Matrix X X F) (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A)
    {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D)
    (hop : ∀ t a, a ∈ S → ∀ i j, localPair D δ (σ (M t a i j))
      (eval x (MvPolynomial.map σ ((ops t a i j)))))
    (words : W → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ B*D)
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D)
    (l : W × Y) (k : Y) :
    let poly := fun t => (∑ a ∈ S, (C (w t a) : MvPolynomial (MarkParam I J) F) • ops t a) +
      (c t).map (C : F →+* MvPolynomial (MarkParam I J) F)
    let actual := fun t => (∑ a ∈ S, w t a • M t a) + c t
    let shift := C α * sliceMatrix poly words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun b => C α * sliceMatrix poly
      words ((out b).map C) (input.map C) l k
    chartWords r id (shift) T = T ∧
    localPair (R*(B*D)^(n+2)) (R*((B*δ)*(B*D)^(n+1)))
      (σ (α * sliceMatrix actual words (directionEndpoint r out) input l k))
      (eval x (MvPolynomial.map σ (shift))) := by
  intro poly actual shift T
  exact ⟨right_slice_words r poly words out input α l k,
    right_receive σ ultra x poly actual words (directionEndpoint r out)
      input α hBD (mul_nonneg hB hd) hα hlen
      (right_letter_receive σ ultra x ops M w c S hB hd hw hc hop) ho hi l k⟩

end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

theorem right_full_receive {K A : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) {Ξ : Type} (letters : Ξ → Matrix X X (MvPolynomial (MarkParam I J) F))
    (raw : Ξ → Matrix X X F) (digits : Z → A → List Ξ)
    (w : Z → A → F) (c : Z → Matrix X X F) (S : Finset A)
    {p : ℕ} {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    (hD : 1 ≤ D) (hdigits : ∀ t a, a ∈ S → (digits t a).length ≤ p)
    (hop : ∀ z i j, localPair D δ (σ (raw z i j))
      (eval x (MvPolynomial.map σ ((letters z i j)))))
    (words : W → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D^(p+1)) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ B*D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D^(p+1))
    (l : W × Y) (k : Y) :
    let ops := fun t a => ((digits t a).map letters).prod
    let M := fun t a => ((digits t a).map raw).prod
    let poly := fun t => (∑ a ∈ S, (C (w t a) : MvPolynomial (MarkParam I J) F) • ops t a) +
      (c t).map (C : F →+* MvPolynomial (MarkParam I J) F)
    let actual := fun t => (∑ a ∈ S, w t a • M t a) + c t
    let shift := C α * sliceMatrix poly words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun b => C α * sliceMatrix poly
      words ((out b).map C) (input.map C) l k
    chartWords r id (shift) T = T ∧
    localPair (R*(B*D^(p+1))^(n+2)) (R*((B*(δ*D^p))*(B*D^(p+1))^(n+1)))
      (σ (α * sliceMatrix actual words (directionEndpoint r out) input l k))
      (eval x (MvPolynomial.map σ (shift))) := by
  intro ops M poly actual shift T
  exact right_path_receive r σ ultra x ops M w c S hB
    (mul_nonneg hd (pow_nonneg (zero_le_one.trans hD) p)) hw hc
    (fun t a ha => right_digit_receive σ ultra x letters raw (digits t a)
      hD hd (hdigits t a ha) (fun z _ => hop z)) words out input α hBD hα hlen ho hi l k

end
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {I J X F W Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

    {m s : ℕ} {Ξ : Type}

theorem right_sample_site {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (raw : Ξ → Matrix X X (MvPolynomial (MarkParam I J) F))
    (actual : Ξ → Matrix X X F) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    {p : ℕ} {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    (hD : 1 ≤ D) (hl : ∀ t z, (digits t z).length ≤ p)
    (hop : ∀ z i j, localPair D δ (σ (actual z i j))
      (eval x (MvPolynomial.map σ ((raw z i j)))))
    (words : W → List (Fin (m*s) × Bool)) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D^(p+1)) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ B*D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D^(p+1))
    (l : W × Y) (k : Y) :
    let base := entryBasis (Ξ := Ξ) (X := X) (F := F)
    let coeff := fun a (b : X × X) => raw a b.1 b.2
    let coef := fun a b => (coeff a b)
    let rawOp := sampledOps (weightedLetters base coeff Finset.univ) digits u
    let op := sampledOps (weightedLetters base coef Finset.univ) digits u
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial (MarkParam I J) F) • rawOp t j) + (c t).map C
    let model := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial (MarkParam I J) F) • op t j) + (c t).map C
    let M := fun t => (∑ j ∈ S, w t j • ((digits t (u t j)).map actual).prod) + c t
    let shift := C α * sliceMatrix poly words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun b => C α * sliceMatrix model words ((out b).map C) (input.map C) l k
    chartWords r id (shift) T = T ∧
    localPair (R*(B*D^(p+1))^(n+2)) (R*((B*(δ*D^p))*(B*D^(p+1))^(n+1)))
      (σ (α * sliceMatrix M words (directionEndpoint r out) input l k))
      (eval x (MvPolynomial.map σ (shift))) := by
  intro base coeff coef rawOp op poly model M shift T
  have hraw : weightedLetters base coeff Finset.univ = raw := weighted_entries raw
  unfold T
  exact right_full_receive r σ ultra x (weightedLetters base coeff Finset.univ)
    actual (fun t a => digits t (u t a)) w c S hB hd hw hc hD (fun t a _ => hl t (u t a))
    (by rw [hraw]; exact hop) words out input α hBD hα hlen ho hi l k

#print axioms right_sample_site
end Q484.Signed.Direct
