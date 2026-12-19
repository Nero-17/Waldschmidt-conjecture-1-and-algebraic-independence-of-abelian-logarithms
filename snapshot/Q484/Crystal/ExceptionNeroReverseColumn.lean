import Q484.Crystal.ExceptionNeroReverseBlock
namespace Q484.Crystal

variable {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [Fintype Ω]

noncomputable def neroColumnRead (c : Ω → K) :
    (Ω × (I → NeroSL K) → K) →ₗ[K] ((I → NeroSL K) → K) :=
  { toFun := fun f g => ∑ ω, c ω * f (ω,g)
    map_add' := by intro f h; funext g; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r f
      funext g
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

theorem exceptionNeroColumnCoordinates (ℓ : (Fin 2 → K) →ₗ[K] K) (x : Fin 2 → K) :
    ℓ x = ℓ ![1,0] * x 0 + ℓ ![0,1] * x 1 := by
  have h : x = x 0 • ![(1:K),0] + x 1 • ![(0:K),1] := by
    funext j
    fin_cases j <;> simp
  exact (congrArg ℓ h).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring)

theorem exceptionNeroReverseColumn (S : Submodule K ((I → NeroSL K) → K))
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (n d t M m k : I → ℕ) (hn : ∀ i, 4 ∣ n i) (hb : ∀ i, 4*d i ≤ n i)
    (ht : ∀ i, t i ≤ d i) (hM : ∀ i, M i = n i-d i) (hm : ∀ i, m i ≤ M i)
    (et : ∀ i, Even (t i)) (em : ∀ i, Even (m i)) (hk : ∀ i, k i ≤ t i)
    (P Q : I → Fin 4 → K × K) (R U : I → Fin 4 → Fin 5 → K)
    (hr : ∀ i (j : Fin 4) (u : Fin 2 → K), fourPolarRead (P i) (Q i) (R i j) (fun _ => u) =
      u 0 ^ j.val * u 1 ^ (3-j.val) * u 0)
    (hu : ∀ i (j : Fin 4) (u : Fin 2 → K), fourPolarRead (P i) (Q i) (U i j) (fun _ => u) =
      u 0 ^ j.val * u 1 ^ (3-j.val) * u 1)
    (G : I → NeroSL K → K)
    (hG : ∀ i, G i ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} (m i)))
    (phys : ∀ f : I → Ω × (I → NeroSL K) → K,
      (∀ i, f i ∈ neroReverseTerms (fun x => ℓ x.1 i ![1,0]) (fun x => ℓ x.1 i ![0,1])
        (fun x => (x.2 i).val) (n i) (t i) (M i) (m i) (P i) (Q i) (R i) (U i)) →
      neroColumnRead c (∏ i, f i) ∈ S) :
    (fun g : I → NeroSL K =>
      (∑ ω, c ω * ∏ i, (ℓ ω i (fun r => (g i).val r 0))^(t i-k i) *
        (ℓ ω i (fun r => (g i).val r 1))^(k i)) * ∏ i, G i (g i)) ∈ S := by
  let A := fun i (x : Ω × (I → NeroSL K)) => ℓ x.1 i ![1,0]
  let B := fun i (x : Ω × (I → NeroSL K)) => ℓ x.1 i ![0,1]
  let g := fun i (x : Ω × (I → NeroSL K)) => x.2 i
  let E := fun i => neroReverseTerms (A i) (B i) (fun x => (g i x).val)
    (n i) (t i) (M i) (m i) (P i) (Q i) (R i) (U i)
  let W := fun i (x : Ω × (I → NeroSL K)) =>
    ℓ x.1 i (fun r => (g i x).val r 0) ^ (t i-k i) *
    ℓ x.1 i (fun r => (g i x).val r 1) ^ (k i) * G i (g i x)
  have hw (i : I) : W i ∈ Submodule.span K (E i) := by
    have h := exceptionNeroReverseBlock (A i) (B i) (g i) (hn i) (hb i) (ht i)
      (hM i) (hm i) (et i) (em i) (hk i) (P i) (Q i) (R i) (U i) (hr i) (hu i) (G i) (hG i)
    convert h using 1
    funext x
    unfold W
    rw [exceptionNeroColumnCoordinates (ℓ x.1 i) (fun r => (g i x).val r 0),
      exceptionNeroColumnCoordinates (ℓ x.1 i) (fun r => (g i x).val r 1)]
  have h := exceptionNeroReverseProduct E W hw (neroColumnRead c) S Finset.univ 1
    (fun f hf => by simpa only [one_mul] using phys f (fun i => hf i (Finset.mem_univ i)))
  rw [one_mul] at h
  convert h using 1
  funext x
  simp only [neroColumnRead,LinearMap.coe_mk,AddHom.coe_mk,Finset.prod_apply,W,g,
    Finset.prod_mul_distrib,Finset.sum_mul,mul_assoc]

#print axioms exceptionNeroReverseColumn
end Q484.Crystal
