import Q484.Crystal.ExceptionNeroFirstArrow

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical

variable {I J K : Type} {k d : ℕ} (w : J → Fin k → I × Fin 4) (first : Fin k)
    [CommRing K] (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) K) (e : Coord I J ≃ Fin d)

def selected (t : Fin k → Fin d) : Prop :=
  ∃ j b, e.symm ∘ t = address w first j b

theorem localTensor_surjective (C : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (h : ∀ l, B l * C l = 1) (j : J) :
    Function.Surjective (localTensor w B j).mulVec := by
  have hi : localTensor w (fun l => B l * C l) j = 1 := by
    ext a b
    change (∏ s, (B (w j s) * C (w j s)) (a s) (b s)) = _
    simp only [h, Matrix.one_apply]
    by_cases he : a = b
    · subst b
      simp
    · obtain ⟨s,hs⟩ := Function.ne_iff.mp he
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
  intro x
  refine ⟨(localTensor w C j).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← localTensor_mul w B C j, hi, Matrix.one_mulVec]

variable [Fintype J]

theorem rightInput_off (x : J → (Fin k → Fin 2) → K) (t : Fin k → Fin d)
    (h : ¬ selected w first e t) : rightInput w first x (e.symm ∘ t) = 0 := by
  simp only [rightInput, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hn : address w first j (bit ∘ (e.symm ∘ t)) ≠ e.symm ∘ t :=
    fun he => h ⟨j, bit ∘ (e.symm ∘ t), he.symm⟩
  exact if_neg hn

theorem rightInput_range_iff (y : (Fin k → Fin d) → K) :
    (∃ x, (fun t => rightInput w first x (e.symm ∘ t)) = y) ↔
      ∀ t, ¬ selected w first e t → y t = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact rightInput_off w first e x
  · intro h
    let x := fun j b => y (e ∘ address w first j b)
    refine ⟨x,?_⟩
    funext t
    by_cases ht : selected w first e t
    · obtain ⟨j,b,hb⟩ := ht
      rw [hb]
      have he : e ∘ address w first j b = t := by
        rw [← hb]
        exact funext fun s => e.apply_symm_apply _
      exact (congrFun (read_rightInput w first j x) b).trans (congrArg y he)
    · exact (rightInput_off w first e x t ht).trans (h t ht).symm

theorem firstA_range_iff (hB : ∀ j, Function.Surjective (localTensor w B j).mulVec)
    (y : (Fin k → Fin d) → K) :
    y ∈ LinearMap.range (firstA w first B e) ↔ ∀ t, ¬ selected w first e t → y t = 0 := by
  rw [← rightInput_range_iff w first e y]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun j => (localTensor w B j).mulVec (fun b => x (j,b)),rfl⟩
  · rintro ⟨x,rfl⟩
    choose z hz using fun j => hB j (x j)
    refine ⟨fun p => z p.1 p.2, ?_⟩
    change (fun t => rightInput w first (fun j => (localTensor w B j).mulVec (z j))
        (e.symm ∘ t)) = _
    rw [show (fun j => (localTensor w B j).mulVec (z j)) = x from funext hz]

theorem firstA_range_of_inverse (C : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (h : ∀ l, B l * C l = 1) (y : (Fin k → Fin d) → K) :
    y ∈ LinearMap.range (firstA w first B e) ↔ ∀ t, ¬ selected w first e t → y t = 0 :=
  firstA_range_iff w first B e (localTensor_surjective w B C h) y

#print axioms localTensor_surjective
#print axioms rightInput_off
#print axioms rightInput_range_iff
#print axioms firstA_range_iff
#print axioms firstA_range_of_inverse
end
end Q484.Crystal.NeroFirstCopy
