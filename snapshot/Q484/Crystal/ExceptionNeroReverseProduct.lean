import Q484.Crystal.ExceptionNeroPhysicalReverse

namespace Q484.Crystal
variable {I Ω K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem exceptionNeroReverseProduct (E : I → Set (Ω → K)) (W : I → Ω → K)
    (hw : ∀ i, W i ∈ Submodule.span K (E i))
    (L : (Ω → K) →ₗ[K] V) (S : Submodule K V)
    (s : Finset I) (z : Ω → K)
    (read : ∀ f : I → Ω → K, (∀ i ∈ s, f i ∈ E i) →
      L (z * ∏ i ∈ s, f i) ∈ S) :
    L (z * ∏ i ∈ s, W i) ∈ S := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simpa using read W (by simp)
  | @insert i s hi ih =>
    let T := (S.comap L).comap (LinearMap.mul K (Ω → K) (z * ∏ k ∈ s, W k))
    suffices h : Submodule.span K (E i) ≤ T by
      have h' : L (z * (∏ k ∈ s, W k) * W i) ∈ S := h (hw i)
      rw [Finset.prod_insert hi,mul_comm (W i),← mul_assoc]
      exact h'
    apply Submodule.span_le.mpr
    intro u hu
    change L (z * (∏ k ∈ s, W k) * u) ∈ S
    rw [mul_right_comm]
    apply ih
    intro f hf
    have h : ∀ k ∈ insert i s, Function.update f i u k ∈ E k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hs
      · simpa using hu
      · have ne : k ≠ i := by rintro rfl; exact hi hs
        simpa only [Function.update_of_ne ne] using hf k hs
    have he : (∏ k ∈ s, Function.update f i u k) = ∏ k ∈ s, f k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      apply Function.update_of_ne
      rintro rfl
      exact hi hk
    have hx := read _ h
    rw [Finset.prod_insert hi,Function.update_self,he,← mul_assoc] at hx
    exact hx

noncomputable def neroReverseWord {D : Type} (a b : Ω → D → K)
    (g : Ω → Matrix (Fin 2) (Fin 2) K) (T : Finset D) (sel : D → Bool) : Ω → K :=
  ∏ i ∈ T, if sel i then (fun x => neroRowLeft (a x) (b x) i (g x))
    else (fun x => neroRowRight (a x) (b x) i (g x))

def neroReverseTerms (A B : Ω → K) (g : Ω → Matrix (Fin 2) (Fin 2) K)
    (n t M m : ℕ) (P Q : Fin 4 → K × K) (R U : Fin 4 → Fin 5 → K) : Set (Ω → K) :=
  {f | ∃ l : ℕ, l ≤ t+m ∧ Even (n-l) ∧
    let J := min t ((t+M-l)/2)
    let e := l-4*(t-J)
    4*(t-J) ≤ l ∧ Even e ∧ 3*(t-J)+J+e ≤ M ∧
    ∃ (z : K) (p q : ℕ), p+q=J ∧
    ∃ (D : Fin (t-J) → Fin 4) (i k : ℕ), i+k=e ∧
    let u := fun x => ![g x 0 0 + z*g x 0 1,g x 1 0 + z*g x 1 1]
    f = fun x => A x^p * B x^q *
      ((∏ h, (A x * fourPolarRead P Q (R (D h)) (fun _ => u x) +
        B x * fourPolarRead P Q (U (D h)) (fun _ => u x))) *
        u x 0 ^ i * u x 1 ^ k)}

theorem exceptionNeroPhysicalReverseProduct [Fintype I] [CharZero K]
    {D : I → Type} [∀ i, DecidableEq (D i)]
    (F : ∀ i, D i → Prop) [∀ i, DecidablePred (F i)]
    (a b : ∀ i, Ω → D i → K) (A B : I → Ω → K)
    (same : ∀ i x r, F i r → a i x r = A i x ∧ b i x r = B i x)
    (fixed : ∀ i r, ¬ F i r → ∃ c d : K, ∀ x, a i x r = c ∧ b i x r = d)
    (g : I → Ω → Matrix (Fin 2) (Fin 2) K) (hg : ∀ i x, (g i x).det = 1)
    (T : ∀ i, Finset (D i)) (sel : ∀ i, D i → Bool)
    (L : (Ω → K) →ₗ[K] V) (S : Submodule K V)
    {n d t M m : I → ℕ} (hn : ∀ i, 4 ∣ n i) (hb : ∀ i, 4*d i ≤ n i)
    (ht : ∀ i, t i ≤ d i) (hM : ∀ i, M i = n i-d i) (hm : ∀ i, m i ≤ M i)
    (et : ∀ i, Even (t i)) (em : ∀ i, Even (m i))
    (total : ∀ i, (T i).card = t i+m i) (sym : ∀ i, ((T i).filter (F i)).card = t i)
    (P Q : I → Fin 4 → K × K) (R U : I → Fin 4 → Fin 5 → K)
    (hr : ∀ i (c : Fin 4) (u : Fin 2 → K), fourPolarRead (P i) (Q i) (R i c) (fun _ => u) =
      u 0 ^ c.val * u 1 ^ (3-c.val) * u 0)
    (hu : ∀ i (c : Fin 4) (u : Fin 2 → K), fourPolarRead (P i) (Q i) (U i c) (fun _ => u) =
      u 0 ^ c.val * u 1 ^ (3-c.val) * u 1)
    (phys : ∀ f : I → Ω → K, (∀ i, f i ∈ neroReverseTerms (A i) (B i) (g i)
      (n i) (t i) (M i) (m i) (P i) (Q i) (R i) (U i)) → L (∏ i, f i) ∈ S) :
    L (∏ i, neroReverseWord (a i) (b i) (g i) (T i) (sel i)) ∈ S := by
  let E := fun i => neroReverseTerms (A i) (B i) (g i)
    (n i) (t i) (M i) (m i) (P i) (Q i) (R i) (U i)
  let W := fun i => neroReverseWord (a i) (b i) (g i) (T i) (sel i)
  have hw (i : I) : W i ∈ Submodule.span K (E i) := by
    refine exceptionNeroPhysicalReverse (F i) (a i) (b i) (A i) (B i) (same i) (fixed i)
      (g i) (hg i) (T i) (sel i) (LinearMap.id : (Ω → K) →ₗ[K] (Ω → K))
      (Submodule.span K (E i)) (hn i) (hb i) (ht i) (hM i) (hm i) (et i) (em i)
      (total i) (sym i) (P i) (Q i) (R i) (U i) (hr i) (hu i) ?_
    intro l len even J e slots par cost z p q pq C r k rk u
    apply Submodule.subset_span
    exact ⟨l,len,even,slots,par,cost,z,p,q,pq,C,r,k,rk,rfl⟩
  have h := exceptionNeroReverseProduct E W hw L S Finset.univ 1
    (fun f hf => by simpa only [one_mul] using phys f (fun i => hf i (Finset.mem_univ i)))
  simpa only [one_mul] using h

#print axioms exceptionNeroReverseProduct
#print axioms exceptionNeroPhysicalReverseProduct
end Q484.Crystal
