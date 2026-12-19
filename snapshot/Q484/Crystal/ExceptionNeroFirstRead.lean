import Q484.Crystal.ExceptionNeroFirstPreserve

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical Q484.Tensor

variable {I J K : Type} [Field K] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (e : Coord I J ≃ Fin d) (c : K) (G : Label I J → Matrix (Fin 2) (Fin 2) K)

def wordTensor (j : J) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) K :=
  Matrix.of fun a b => ∏ s, G (copy w first j s) (a s) (b s)

theorem receive_word (y : (Fin k → Fin d) → K) (j : J) (a : Fin k → Fin 2) :
    (tensorMatrix k (receiveMatrix e c G)).mulVec y (e ∘ address w first j a) =
      (wordTensor w first G j).mulVec (fun b => y (e ∘ address w first j b)) a := by
  let f := fun b : Fin k → Fin 2 => e ∘ address w first j b
  have hf : Function.Injective f := by
    intro b u h
    have ha : address w first j b = address w first j u :=
      funext fun s => e.injective (congrFun h s)
    exact (address_inj w first ha).2
  let F := fun t : Fin k → Fin d =>
    (∏ s, receiveMatrix e c G (f a s) (t s)) * y t
  change (∑ t, F t) = ∑ b, wordTensor w first G j a b * y (f b)
  have restrict : (∑ t, F t) = ∑ b, F (f b) := by
    rw [← Finset.sum_image hf.injOn]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    have hn : address w first j (bit ∘ (e.symm ∘ t)) ≠ e.symm ∘ t := by
      intro he
      apply ht
      refine Finset.mem_image.mpr ⟨bit ∘ (e.symm ∘ t), Finset.mem_univ _, ?_⟩
      exact (congrArg (fun z => e ∘ z) he).trans (funext fun s => e.apply_symm_apply (t s))
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hn
    have hz : receiveMatrix e c G (f a s) (t s) = 0 := by
      change Sum.inr (copy w first j s, bit (e.symm (t s))) ≠ e.symm (t s) at hs
      cases he : e.symm (t s) with
      | inl u => simp [receiveMatrix, f, address, he]
      | inr p =>
        obtain ⟨l,b⟩ := p
        rw [he] at hs
        have hne : copy w first j s ≠ l := by
          intro h
          rw [h] at hs
          exact hs rfl
        simp [receiveMatrix, f, address, he, hne]
    unfold F
    rw [Finset.prod_eq_zero (Finset.mem_univ s) hz, zero_mul]
  rw [restrict]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [F, f, receiveMatrix, address, wordTensor]

variable [Fintype J]

def readWords (Φ : J → (Fin k → Fin 2) → K) (y : (Fin k → Fin d) → K) : K :=
  ∑ j, ∑ a, Φ j a * y (e ∘ address w first j a)

theorem firstRead (Φ : J → (Fin k → Fin 2) → K) (x : J × (Fin k → Fin 2) → K) :
    readWords w first e Φ ((tensorMatrix k (receiveMatrix e c G)).mulVec
      (firstA w first B e x)) =
      ∑ j, ∑ a, Φ j a * (wordTensor w first G j).mulVec
        ((localTensor w B j).mulVec (fun b => x (j,b))) a := by
  unfold readWords
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [receive_word w first e c G (firstA w first B e x) j a]
  have h : (fun b => firstA w first B e x (e ∘ address w first j b)) =
      (localTensor w B j).mulVec (fun b => x (j,b)) := by
    funext b
    let z := fun i => (localTensor w B i).mulVec (fun u => x (i,u))
    change rightInput w first z (e.symm ∘ (e ∘ address w first j b)) = z j b
    rw [show e.symm ∘ (e ∘ address w first j b) = address w first j b from
      funext fun s => e.symm_apply_apply _]
    exact congrFun (read_rightInput w first j z) b
  rw [h]

end
end Q484.Crystal.NeroFirstCopy
