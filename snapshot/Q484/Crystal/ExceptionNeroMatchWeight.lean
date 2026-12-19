import Q484.Crystal.ExceptionNeroMatching
namespace Q484.Crystal
variable {I Ω K : Type} [Field K] [DecidableEq I]

noncomputable def neroMatchSpace (A B : Ω → K) (j : ℕ) : Submodule K (Ω → K) :=
  Submodule.span K {f : Ω → K | ∃ p q : ℕ, p+q=j ∧ f=A^p*B^q}

theorem exceptionNeroMatchStep (A B w : Ω → K) {j : ℕ}
    (hw : w ∈ neroMatchSpace A B j) (c d : K) :
    (c • A - d • B) * w ∈ neroMatchSpace A B (j+1) := by
  let S := neroMatchSpace A B (j+1)
  let L := LinearMap.mul K (Ω → K) (c • A - d • B)
  suffices h : neroMatchSpace A B j ≤ S.comap L from h hw
  apply Submodule.span_le.mpr
  rintro f ⟨p,q,hpq,rfl⟩
  change (c • A - d • B) * (A^p * B^q) ∈ S
  have h₁ : A^(p+1)*B^q ∈ S := Submodule.subset_span ⟨p+1,q,by omega,rfl⟩
  have h₂ : A^p*B^(q+1) ∈ S := Submodule.subset_span ⟨p,q+1,by omega,rfl⟩
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,← mul_assoc,← pow_succ',
    mul_left_comm B,← pow_succ']
  exact S.sub_mem (S.smul_mem c h₁) (S.smul_mem d h₂)

theorem exceptionNeroMatchWeight (F : I → Prop) [DecidablePred F]
    (a b : Ω → I → K) (A B : Ω → K)
    (same : ∀ x i, F i → a x i = A x ∧ b x i = B x)
    (fixed : ∀ i, ¬ F i → ∃ c d : K, ∀ x, a x i = c ∧ b x i = d)
    {T s : Finset I} {w : Ω → K}
    (p : NeroMatching (fun i k x => a x i * b x k - b x i * a x k) T s w)
    (hw : w ≠ 0) {j : ℕ} (cnt : (T.filter F).card = (s.filter F).card+j) :
    w ∈ Submodule.span K {f : Ω → K | ∃ p q : ℕ, p+q=j ∧ f=A^p*B^q} := by
  suffices H : ∃ l, (T.filter F).card = (s.filter F).card+l ∧ w ∈ neroMatchSpace A B l by
    obtain ⟨l,hl,h⟩ := H
    have he : l = j := by omega
    subst l
    exact h
  clear cnt j
  induction p with
  | start => exact ⟨0,by simp,Submodule.subset_span ⟨0,0,rfl,by simp⟩⟩
  | @pair s w i k hi hk ne prev ih =>
    obtain ⟨l,hl,hprev⟩ := ih (right_ne_zero_of_mul hw)
    by_cases fi : F i
    · by_cases fk : F k
      · exfalso
        apply left_ne_zero_of_mul hw
        funext x
        simp only [(same x i fi).1,(same x i fi).2,(same x k fk).1,(same x k fk).2,
          mul_comm,sub_self,Pi.zero_apply]
      · obtain ⟨c,d,h⟩ := fixed k fk
        have e : (fun x => a x i * b x k - b x i * a x k) = d • A - c • B := by
          funext x
          simp only [(same x i fi).1,(same x i fi).2,(h x).1,(h x).2,Pi.sub_apply,
            Pi.smul_apply,smul_eq_mul,mul_comm]
        simp [Finset.filter_insert,fi,fk,hi] at hl
        rw [e]
        exact ⟨l+1,by omega,exceptionNeroMatchStep A B w hprev d c⟩
    · obtain ⟨c,d,h⟩ := fixed i fi
      by_cases fk : F k
      · have e : (fun x => a x i * b x k - b x i * a x k) = (-d) • A - (-c) • B := by
          funext x
          simp only [(same x k fk).1,(same x k fk).2,(h x).1,(h x).2,Pi.sub_apply,
            Pi.smul_apply,smul_eq_mul]
          ring
        simp [Finset.filter_insert,fi,fk,hk] at hl
        rw [e]
        exact ⟨l+1,by omega,exceptionNeroMatchStep A B w hprev (-d) (-c)⟩
      · obtain ⟨c',d',h'⟩ := fixed k fk
        have e : (fun x => a x i * b x k - b x i * a x k) * w = (c*d'-d*c') • w := by
          funext x
          simp only [Pi.mul_apply,(h x).1,(h x).2,(h' x).1,(h' x).2,Pi.smul_apply,smul_eq_mul]
        rw [e]
        simp [Finset.filter_insert,fi,fk] at hl
        exact ⟨l,hl,(neroMatchSpace A B l).smul_mem _ hprev⟩

#print axioms exceptionNeroMatchStep
#print axioms exceptionNeroMatchWeight
end Q484.Crystal
