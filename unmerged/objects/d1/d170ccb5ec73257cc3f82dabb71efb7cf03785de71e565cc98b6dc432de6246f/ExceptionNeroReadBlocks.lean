import Q484.Crystal.ExceptionNeroReadCubic
import Q484.Crystal.ExceptionNeroReadMono
import Q484.Crystal.ExceptionNeroReadCoeff

namespace Q484.Crystal
variable {I Ω K V : Type} [DecidableEq I] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

theorem exceptionNeroReadBlocks (S : Submodule K V) (L : (Ω → K) →ₗ[K] V)
    (F : I → Prop) [DecidablePred F] (s : Finset I) (a b : Ω → I → K)
    (g : Ω → Matrix (Fin 2) (Fin 2) K) (A B w : Ω → K)
    {t j J e : ℕ} (cnt : (s.filter F).card+j=t) (lo : j ≤ J) (hi : J ≤ t)
    (slots : s.card = 4*(t-J)+e)
    (same : ∀ x i, F i → a x i = A x ∧ b x i = B x)
    (fixed : ∀ i ∈ s.filter (fun i => ¬ F i), ∃ c d : K, ∀ x, a x i = c ∧ b x i = d)
    (P Q : Fin 4 → K × K) (R T : Fin 4 → Fin 5 → K)
    (hr : ∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead P Q (R d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 0)
    (hs : ∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead P Q (T d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 1)
    (read : ∀ (z : K) (p q : ℕ), p+q=J-j →
      ∀ (d : Fin (t-J) → Fin 4) (i l : ℕ), i+l=e →
      let u := fun x => ![g x 0 0 + z * g x 0 1, g x 1 0 + z * g x 1 1]
      L (fun x => A x^p * B x^q *
        ((∏ k, (A x * fourPolarRead P Q (R (d k)) (fun _ => u x) +
          B x * fourPolarRead P Q (T (d k)) (fun _ => u x))) *
          u x 0 ^ i * u x 1 ^ l) * w x) ∈ S)
    (r : ℕ) :
    L (neroCoeff (fun i x => neroRowLeft (a x) (b x) i (g x))
      (fun i x => neroRowRight (a x) (b x) i (g x)) s r * w) ∈ S := by
  refine exceptionNeroReadCoeff S L F s a b g A B w cnt lo hi same ?_ r
  intro z p q hp
  let u := fun x => g x 0 0 + z * g x 0 1
  let v := fun x => g x 1 0 + z * g x 1 1
  refine exceptionNeroReadMonoRows (S.comap L) _ a b u v
    ((A*u)^p*(B*v)^q*(A*u+B*v)^(t-J)) w fixed ?_
  intro m n hmn
  have total := Finset.card_filter_add_card_filter_not (s := s) F
  obtain ⟨d,i,l,hil,H⟩ := exceptionNeroReadCubic P Q R T hr hs
    (a:=p+m) (b:=q+n) (k:=t-J) (e:=e) (by omega)
  have h := read z p q hp d i l hil
  apply (show ∀ f f' : Ω → K, L f ∈ S → f = f' → f' ∈ S.comap L from
    fun _ _ hf eq => eq ▸ hf) _ _ h
  funext x
  dsimp only
  rw [H]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, u, v, mul_pow, pow_add]
  ring

#print axioms exceptionNeroReadBlocks
end Q484.Crystal
