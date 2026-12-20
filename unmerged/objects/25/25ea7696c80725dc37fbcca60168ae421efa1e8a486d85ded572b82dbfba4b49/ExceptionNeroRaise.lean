import Mathlib
namespace Q484.Crystal
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {t : ℕ}

def neroRaiseBasis (K : Type) [Field K] (b i : Fin 2) : K := if i = b then 1 else 0

theorem exceptionNeroRaise (f : MultilinearMap (RingHom.id K) (fun _ : Fin t => Fin 2 → K) V)
    (v : Fin t → Fin 2 → K) (s : Finset (Fin t)) :
    f v = ∑ c ∈ s.powerset, (∏ i ∈ s, v i (if i ∈ c then 0 else 1)) •
      f (fun i => if i ∈ s then neroRaiseBasis K (if i ∈ c then 0 else 1) else v i) := by
  let a := fun i => if i ∈ s then v i 0 • neroRaiseBasis K 0 else 0
  let b := fun i => if i ∈ s then v i 1 • neroRaiseBasis K 1 else v i
  have he : a + b = v := by
    funext i j
    by_cases hi : i ∈ s
    · fin_cases j <;> simp [a,b,hi,neroRaiseBasis]
    · simp [a,b,hi]
  have h := f.map_add_univ a b
  rw [he] at h
  refine h.trans ?_
  calc
    _ = ∑ c ∈ s.powerset, f (c.piecewise a b) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      obtain ⟨i,hic,his⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr hc)
      exact f.map_coord_zero i (by simp [hic,a,his])
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      let d := fun i => if i ∈ s then v i (if i ∈ c then 0 else 1) else 1
      have hp : ∏ i, d i = ∏ i ∈ s, v i (if i ∈ c then 0 else 1) := by
        unfold d
        rw [← Finset.prod_filter]
        simp
      have hs := f.map_smul_univ d
        (fun i => if i ∈ s then neroRaiseBasis K (if i ∈ c then 0 else 1) else v i)
      simp only [RingHom.id_apply] at hs
      rw [← hp,← hs]
      congr 1
      funext i
      by_cases hi : i ∈ c
      · simp [hi,Finset.mem_powerset.mp hc hi,a,d]
      · by_cases his : i ∈ s <;> simp [hi,his,b,d]

theorem exceptionNeroRaiseBudget {M l j : ℕ} (fixed : Finset (Fin t))
    (hf : fixed.card = j) (hl : t ≤ l+j) (hj : j ≤ min t ((t+M-l)/2)) :
    let J := min t ((t+M-l)/2)
    ∃ s : Finset (Fin t), s ⊆ fixedᶜ ∧ s.card = J-j ∧
      (fixed ∪ s).card = J ∧ (l+j-t)+s.card = l+J-t := by
  let J := min t ((t+M-l)/2)
  have ht : J ≤ t := min_le_left _ _
  have hle : J-j ≤ (fixedᶜ).card := by
    rw [Finset.card_compl,Fintype.card_fin,hf]
    omega
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq hle
  have hd : Disjoint fixed s := Finset.disjoint_left.mpr fun _ hi hi' =>
    (Finset.mem_compl.mp (hs hi')) hi
  refine ⟨s,hs,he,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd,hf,he]
    omega
  · omega

#print axioms exceptionNeroRaise
#print axioms exceptionNeroRaiseBudget
end Q484.Crystal
