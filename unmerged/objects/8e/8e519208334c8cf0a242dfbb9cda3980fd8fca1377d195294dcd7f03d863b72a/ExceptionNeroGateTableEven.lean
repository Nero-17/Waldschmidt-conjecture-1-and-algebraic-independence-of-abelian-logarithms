import Q484.Crystal.ExceptionNeroGateLift

namespace Q484.Crystal
open scoped Classical
variable {K I D : Type} [Field K] [Fintype I] [Fintype D]

/-- Only the multipliers needed for the images of the coordinate columns occur.
The extra column for each coordinate is the difference of two lifts. -/
theorem exceptionNeroGateTableEven
    (M : I → ℕ) (F : (I → NeroSL K) → K)
    (T : (D → K) →ₗ[K] ((I → NeroSL K) → K))
    (act : (I → NeroSL K) → (D → K) → (D → K))
    (equiv : ∀ g x, T (act g x) = neroRightTranslate g (T x))
    (safe : ∀ i : D, T (Pi.single i 1) ∈ neroGateSpan M F)
    (lift : ∀ G ∈ neroEvenProducts K M, ∃ x, T x = F * G)
    (base : ∃ x, T x = F) :
    ∃ (J : Type) (_ : Fintype J) (v : J → D → K),
      (∃ j, T (v j) = F) ∧
      (∀ j, ∃ G ∈ neroEvenProducts K M, T (v j) = F * G) ∧
      ∀ W : Submodule K (D → K), (∀ j, v j ∈ W) →
        (∀ g x, x ∈ W → act g x ∈ W) → ∀ i : D, Pi.single i 1 ∈ W := by
  classical
  obtain ⟨x₀,h₀⟩ := base
  have reps (i : D) : ∃ (n : ℕ) (c : Fin n → K)
      (a : Fin n → I → NeroSL K) (v : Fin n → D → K),
      (∀ j, ∃ G ∈ neroEvenProducts K M, T (v j) = F * G) ∧
      T (∑ j, c j • act (a j) (v j)) = T (Pi.single i 1) := by
    obtain ⟨n,c,Y,hy⟩ := Submodule.mem_span_set'.mp (safe i)
    choose a G hG eq using fun j => (Y j).property
    choose v hv using fun j => lift (G j) (hG j)
    refine ⟨n,c,a,v,fun j => ⟨G j,hG j,hv j⟩,?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hy
    intro j _
    rw [map_smul,equiv,hv,eq j]
  choose n c a v hv he using reps
  let J := Unit ⊕ (D ⊕ (Σ i : D, Fin (n i)))
  let r (i : D) := ∑ j, c i j • act (a i j) (v i j)
  let w : J → D → K := Sum.elim (fun _ => x₀)
    (Sum.elim (fun i => Pi.single i 1 - r i) (fun z => v z.1 z.2))
  refine ⟨J,inferInstance,w,⟨.inl (),h₀⟩,?_,?_⟩
  · rintro (_ | (i | ⟨i,j⟩))
    · exact ⟨1, exceptionNeroGateUnit M, by change T x₀ = _; rw [h₀,mul_one]⟩
    · refine ⟨0,(neroEvenProducts K M).zero_mem,?_⟩
      change T (Pi.single i 1 - r i) = _
      rw [map_sub,show T (r i) = _ from he i,sub_self,mul_zero]
    · exact hv i j
  · intro W hw hs i
    have hr : r i ∈ W := by
      exact W.sum_mem fun j _ => W.smul_mem _ (hs _ _ (hw (.inr (.inr ⟨i,j⟩))))
    have hsub : Pi.single i 1 - r i ∈ W := hw (.inr (.inl i))
    simpa only [sub_add_cancel] using W.add_mem hsub hr

#print axioms exceptionNeroGateTableEven
end Q484.Crystal

