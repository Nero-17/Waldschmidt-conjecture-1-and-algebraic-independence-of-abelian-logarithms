import Q484.Crystal.ExceptionNeroGateAtFour

namespace Q484.Crystal
open scoped Classical
variable {K I Ω : Type} [Field K] [Fintype I]

noncomputable def neroRowOrbitSpan (rows : Set ((I → NeroSL K) → K)) :=
  Submodule.span K {f | ∃ (A : I → NeroSL K) (Z : (I → NeroSL K) → K),
    Z ∈ rows ∧ f = neroRightTranslate A Z}

theorem exceptionNeroRowOrbitStable (rows : Set ((I → NeroSL K) → K)) :
    ∀ A f, f ∈ neroRowOrbitSpan rows → neroRightTranslate A f ∈ neroRowOrbitSpan rows := by
  intro A f hf
  let T : ((I → NeroSL K) → K) →ₗ[K] ((I → NeroSL K) → K) :=
    { toFun := neroRightTranslate A
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices h : neroRowOrbitSpan rows ≤ (neroRowOrbitSpan rows).comap T from h hf
  apply Submodule.span_le.mpr
  rintro _ ⟨B,Z,hZ,rfl⟩
  change neroRightTranslate A (neroRightTranslate B Z) ∈ neroRowOrbitSpan rows
  apply Submodule.subset_span
  refine ⟨fun i => ⟨(A i).val * (B i).val, by
    rw [Matrix.det_mul, (A i).property, (B i).property, one_mul]⟩, Z, hZ, ?_⟩
  funext x
  unfold neroRightTranslate
  apply congrArg Z
  funext i
  apply Subtype.ext
  exact Matrix.mul_assoc _ _ _

theorem exceptionNeroRowOrbitStart (rows : Set ((I → NeroSL K) → K)) :
    rows ⊆ neroRowOrbitSpan rows := by
  intro Z hZ
  apply Submodule.subset_span
  refine ⟨fun _ => ⟨1, Matrix.det_one⟩, Z, hZ, ?_⟩
  funext x
  unfold neroRightTranslate
  apply congrArg Z
  funext i
  apply Subtype.ext
  exact (Matrix.mul_one _).symm

variable [CharZero K] [DecidableEq I] [Fintype Ω]

theorem exceptionNeroGateReverse (w : K) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i) :
    ∃ R U : Fin 4 → Fin 5 → K,
      neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆
        neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c) ∧
      ∀ G ∈ neroEvenProducts K (fun i => 3*d i),
        ∃ (n : ℕ) (b : Fin n → K) (A : Fin n → I → NeroSL K)
          (Z : Fin n → (I → NeroSL K) → K),
          (∀ j, Z j ∈ neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U) ∧
          (∑ j, b j • neroRightTranslate (A j) (Z j)) = neroPolarFunction t k ℓ c * G := by
  obtain ⟨R,U,H⟩ := exceptionNeroJointImage (I := I) (Ω := Ω) w hw
  let M := fun i => 3*d i
  let F := neroPolarFunction t k ℓ c
  let rows := neroJointRows ℓ c (fun i => 4*d i) M t k w R U
  have eqv := fun (S : Submodule K ((I → NeroSL K) → K)) =>
    H S ℓ c (fun i => 4*d i) d M t k (fun i => dvd_mul_right 4 (d i))
      (fun _ => le_rfl) ht (fun i => by unfold M; omega) et hk
  refine ⟨R,U,(eqv _ (exceptionNeroGateStable M F)).mpr (exceptionNeroGateStart M F),?_⟩
  intro G hG
  have mem := (eqv _ (exceptionNeroRowOrbitStable rows)).mp (exceptionNeroRowOrbitStart rows) G hG
  obtain ⟨n,b,Y,hy⟩ := Submodule.mem_span_set'.mp mem
  choose A Z hZ eq using fun j => (Y j).property
  refine ⟨n,b,A,Z,hZ,?_⟩
  exact (Finset.sum_congr rfl fun j _ => congrArg (fun x => b j • x) (eq j).symm).trans hy

#print axioms exceptionNeroGateReverse
end Q484.Crystal
