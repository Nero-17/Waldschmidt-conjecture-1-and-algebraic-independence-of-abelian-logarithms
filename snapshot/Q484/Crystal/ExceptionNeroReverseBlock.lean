import Q484.Crystal.ExceptionNeroColumnWords

namespace Q484.Crystal
variable {K Ω : Type} [Field K] [CharZero K]

theorem exceptionNeroReverseBlock (A B : Ω → K) (g : Ω → NeroSL K)
    {n d t M m k : ℕ} (hn : 4 ∣ n) (hb : 4*d ≤ n) (ht : t ≤ d)
    (hM : M = n-d) (hm : m ≤ M) (et : Even t) (em : Even m) (hk : k ≤ t)
    (P Q : Fin 4 → K × K) (R U : Fin 4 → Fin 5 → K)
    (hr : ∀ (c : Fin 4) (u : Fin 2 → K), fourPolarRead P Q (R c) (fun _ => u) =
      u 0 ^ c.val * u 1 ^ (3-c.val) * u 0)
    (hu : ∀ (c : Fin 4) (u : Fin 2 → K), fourPolarRead P Q (U c) (fun _ => u) =
      u 0 ^ c.val * u 1 ^ (3-c.val) * u 1)
    (G : NeroSL K → K) (hG : G ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} m)) :
    (fun x => (A x * (g x).val 0 0 + B x * (g x).val 1 0)^(t-k) *
       (A x * (g x).val 0 1 + B x * (g x).val 1 1)^k * G (g x)) ∈
      Submodule.span K (neroReverseTerms A B (fun x => (g x).val) n t M m P Q R U) := by
  classical
  let S := Submodule.span K (neroReverseTerms A B (fun x => (g x).val) n t M m P Q R U)
  let C := fun x => (A x * (g x).val 0 0 + B x * (g x).val 1 0)^(t-k) *
       (A x * (g x).val 0 1 + B x * (g x).val 1 1)^k
  let L : (NeroSL K → K) →ₗ[K] (Ω → K) :=
    { toFun := fun f x => C x * f (g x)
      map_add' := by intro f h; funext x; exact mul_add _ _ _
      map_smul' := by
        intro c f
        funext x
        change C x * (c * f (g x)) = c * (C x * f (g x))
        exact mul_left_comm _ _ _ }
  suffices he : Submodule.span K (neroColumnWords K m) ≤ S.comap L from
    he (exceptionNeroColumnWords m hG)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,sel,rfl⟩
  let F : (Fin (t-k) ⊕ Fin k) ⊕ Fin m → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let u := fun x => Sum.elim (fun _ : Fin (t-k) ⊕ Fin k => A x) a
  let v := fun x => Sum.elim (fun _ : Fin (t-k) ⊕ Fin k => B x) b
  let chooseCol := Sum.elim (Sum.elim (fun _ : Fin (t-k) => true) (fun _ : Fin k => false)) sel
  have hcard : (Finset.univ.filter F).card = t := by
    rw [Finset.card_filter,Fintype.sum_sum_type]
    simp [F,Fintype.card_sum,Nat.sub_add_cancel hk]
  have same : ∀ x i, F i → u x i = A x ∧ v x i = B x := by
    intro x i
    cases i <;> simp [F,u,v]
  have fixed : ∀ i, ¬ F i → ∃ c d : K, ∀ x, u x i = c ∧ v x i = d := by
    rintro (i|i) hi
    · exact (hi trivial).elim
    · exact ⟨a i,b i,fun _ => ⟨rfl,rfl⟩⟩
  have H : neroReverseWord u v (fun x => (g x).val) Finset.univ chooseCol ∈ S := by
    refine exceptionNeroPhysicalReverse F u v A B same fixed (fun x => (g x).val)
      (fun x => (g x).property) Finset.univ chooseCol
      (LinearMap.id : (Ω → K) →ₗ[K] (Ω → K)) S hn hb ht hM hm et em
      (by simp [Fintype.card_sum,Nat.sub_add_cancel hk]) hcard P Q R U hr hu ?_
    intro l len even J e slots par cost z p q pq D r j rj y
    apply Submodule.subset_span
    exact ⟨l,len,even,slots,par,cost,z,p,q,pq,D,r,j,rj,rfl⟩
  change L _ ∈ S
  convert H using 1
  funext x
  simp only [L,LinearMap.coe_mk, AddHom.coe_mk,C,neroReverseWord,
    Fintype.prod_sum_type,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    chooseCol,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,
    Pi.mul_apply, Pi.pow_apply,Finset.prod_apply,neroRowLeft,neroRowRight,u,v]
  simp only [↓reduceIte,if_neg (show ¬ (false = true) by decide),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  · apply congrArg (fun y : K => (A x * (g x).val 0 0 + B x * (g x).val 1 0)^(t-k) * y)
    exact (show (∏ _i : Fin k, (A x * (g x).val 0 1 + B x * (g x).val 1 1)) =
      (A x * (g x).val 0 1 + B x * (g x).val 1 1)^k by simp).symm
  apply Finset.prod_congr rfl
  intro i _
  have expand (s : Bool) :
      neroColumnFactor (a i) (b i) s (g x) =
        (if s then (fun y => a i * (g y).val 0 0 + b i * (g y).val 1 0)
        else (fun y => a i * (g y).val 0 1 + b i * (g y).val 1 1)) x := by
    cases s <;> rfl
  exact expand (sel i)

#print axioms exceptionNeroReverseBlock
end Q484.Crystal
