import Q484.Crystal.ExceptionNeroMatchWeight
import Q484.Crystal.ExceptionNeroReadBlocks
namespace Q484.Crystal
variable {I Ω K V : Type} [DecidableEq I] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

/-- The entire matching expansion uses only physical labels and a fixed
number of differentiated directions.  The linear map is common to all
pure powers and all summands. -/
theorem exceptionNeroPhysicalReverse
    (F : I → Prop) [DecidablePred F] (a b : Ω → I → K) (A B : Ω → K)
    (same : ∀ x i, F i → a x i = A x ∧ b x i = B x)
    (fixed : ∀ i, ¬ F i → ∃ c d : K, ∀ x, a x i = c ∧ b x i = d)
    (g : Ω → Matrix (Fin 2) (Fin 2) K) (hg : ∀ x, (g x).det = 1)
    (T : Finset I) (sel : I → Bool) (L : (Ω → K) →ₗ[K] V) (S : Submodule K V)
    {n d t M m : ℕ} (hn : 4 ∣ n) (hb : 4*d ≤ n) (ht : t ≤ d)
    (hM : M = n-d) (hm : m ≤ M) (et : Even t) (em : Even m)
    (total : T.card = t+m) (sym : (T.filter F).card = t)
    (P Q : Fin 4 → K × K) (R U : Fin 4 → Fin 5 → K)
    (hr : ∀ (c : Fin 4) (u : Fin 2 → K), fourPolarRead P Q (R c) (fun _ => u) =
      u 0 ^ c.val * u 1 ^ (3-c.val) * u 0)
    (hu : ∀ (c : Fin 4) (u : Fin 2 → K), fourPolarRead P Q (U c) (fun _ => u) =
      u 0 ^ c.val * u 1 ^ (3-c.val) * u 1)
    (phys : ∀ (l : ℕ), l ≤ t+m → Even (n-l) →
      let J := min t ((t+M-l)/2)
      let e := l-4*(t-J)
      4*(t-J) ≤ l → Even e → 3*(t-J)+J+e ≤ M →
      ∀ (z : K) (p q : ℕ), p+q=J →
      ∀ (D : Fin (t-J) → Fin 4) (i k : ℕ), i+k=e →
      let u := fun x => ![g x 0 0 + z*g x 0 1,g x 1 0 + z*g x 1 1]
      L (fun x => A x^p * B x^q *
        ((∏ h, (A x * fourPolarRead P Q (R (D h)) (fun _ => u x) +
          B x * fourPolarRead P Q (U (D h)) (fun _ => u x))) *
          u x 0 ^ i * u x 1 ^ k)) ∈ S) :
    L (∏ i ∈ T, if sel i then (fun x => neroRowLeft (a x) (b x) i (g x))
        else (fun x => neroRowRight (a x) (b x) i (g x))) ∈ S := by
  have eq (x : Ω) (i k : I) (fi : F i) (fk : F k) :
      a x i = a x k ∧ b x i = b x k :=
    ⟨(same x i fi).1.trans (same x k fk).1.symm,
     (same x i fi).2.trans (same x k fk).2.symm⟩
  refine exceptionNeroBackwardRead F a b eq g hg T sel L S hn hb ht hM hm et em total sym ?_
  intro s w mat hw h j len cnt _ _
  intro J lo slots even unused cost r
  have weight := exceptionNeroMatchWeight F a b A B same fixed mat hw (j:=j) (sym.trans cnt.symm)
  refine exceptionNeroReadBlocks S L F s a b g A B w cnt (J:=J) (e:=s.card-4*(t-J))
    lo (min_le_left _ _) (by omega) same
    (fun i hi => fixed i (Finset.mem_filter.mp hi).2) P Q R U hr hu ?_ r
  intro z p q hp D i k hik
  let u := fun x => ![g x 0 0 + z*g x 0 1,g x 1 0 + z*g x 1 1]
  let Y := fun x => ((∏ h, (A x * fourPolarRead P Q (R (D h)) (fun _ => u x) +
    B x * fourPolarRead P Q (U (D h)) (fun _ => u x))) * u x 0 ^ i * u x 1 ^ k)
  let f := fun x => A x^p * B x^q * Y x
  suffices H : neroMatchSpace A B j ≤ (S.comap L).comap (LinearMap.mul K (Ω → K) f) from H weight
  apply Submodule.span_le.mpr
  rintro _ ⟨p',q',hp',rfl⟩
  change L (f * (A^p' * B^q')) ∈ S
  have he : f * (A^p' * B^q') =
      (fun x => A x^(p+p') * B x^(q+q') * Y x) := by
    funext x
    simp only [Pi.mul_apply,Pi.pow_apply,f,pow_add]
    ring
  rw [he]
  exact phys s.card (by omega) unused slots even cost z (p+p') (q+q') (by omega) D i k hik

#print axioms exceptionNeroPhysicalReverse
end Q484.Crystal
