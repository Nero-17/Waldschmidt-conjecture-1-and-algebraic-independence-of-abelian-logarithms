import Q484.Crystal.ExceptionNeroFreeFill
import Q484.Crystal.ExceptionNeroFreeCore

namespace Q484.Crystal
variable {K Z : Type} [Field K] [CharZero K]

/-- A complete single-port term. All directions, labels and right inputs
are chosen before evaluating at the summand and the group element. -/
def neroFreeTerms (ℓ : Z → (Fin 2 → K) →ₗ[K] K) (g : Z → NeroSL K)
    (n t M m : ℕ) (P Q : Fin 4 → K × K) (R U : Fin 4 → Fin 5 → K) : Set (Z → K) :=
  {f | ∃ l : ℕ, l ≤ t+m ∧ Even (n-l) ∧
    let J := min t ((t+M-l)/2)
    let e := l-4*(t-J)
    4*(t-J) ≤ l ∧ Even e ∧ 3*(t-J)+J+e ≤ M ∧
    ∃ (D : Fin (t-J) → Fin 4) (v : Fin (t-J) → Fin 4 → Fin 2 → K) (a : Fin J → Fin 2)
      (c : Fin (e/4) → Fin 5 → K) (i : Fin 3)
      (w : Fin (e/4) → Fin 4 → Fin 2 → K) (b b' : Fin 2 → K),
    f = fun x => (∏ j, ℓ x (neroPhysicalH P Q R U D v a (g x) j)) *
        neroFreeFill P Q c (e%4) i w b b' (g x)}

theorem exceptionNeroFreeTerms (ℓ : Z → (Fin 2 → K) →ₗ[K] K) (g : Z → NeroSL K)
    (n t M m : ℕ) (w : K) (hw : w^2 = -3)
    (R U : Fin 4 → Fin 5 → K) :
    let P := neroConcreteNormalize (neroConcreteP w)
    let Q := neroConcreteNormalize (neroConcreteQ w)
    (∀ d (u : Fin 2 → K), fourPolarRead P Q (R d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 0) →
    (∀ d (u : Fin 2 → K), fourPolarRead P Q (U d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 1) →
    neroReverseTerms (fun x => ℓ x ![1,0]) (fun x => ℓ x ![0,1])
      (fun x => (g x).val) n t M m P Q R U ⊆
      Submodule.span K (neroFreeTerms ℓ g n t M m P Q R U) := by
  intro P Q hr hu f hf
  obtain ⟨l,len,even,slots,par,cost,z,p,q,pq,D,i,k,ik,rfl⟩ := hf
  obtain ⟨a,core⟩ := exceptionNeroFreeCore P Q R U pq D z
  have F := exceptionNeroFreeFill w hw R U hr hu g z
    (show Even (i+k) by rw [ik]; exact par)
  rw [ik] at F
  obtain ⟨c,_,fill⟩ := F
  let S := Submodule.span K (neroFreeTerms ℓ g n t M m P Q R U)
  let A := fun x => ∏ j, ℓ x (neroPhysicalH P Q R U D (fun _ _ => ![1,z]) a (g x) j)
  have mem : (fun x => ((g x).val 0 0 + z * (g x).val 0 1)^i *
      ((g x).val 1 0 + z * (g x).val 1 1)^k) ∈
      S.comap (LinearMap.mul K (Z → K) A) := by
    refine (Submodule.span_le.mpr ?_) fill
    rintro _ ⟨b,rfl⟩
    apply Submodule.subset_span
    exact ⟨l,len,even,slots,par,cost,D,(fun _ _ => ![1,z]),a,c,b,
      (fun _ _ => ![1,z]),![1,z],![1,z],rfl⟩
  change A * _ ∈ S at mem
  change _ ∈ S
  convert mem using 1
  funext x
  rw [Pi.mul_apply]
  unfold A
  rw [core (g x) (ℓ x)]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

#print axioms exceptionNeroFreeTerms
end Q484.Crystal


