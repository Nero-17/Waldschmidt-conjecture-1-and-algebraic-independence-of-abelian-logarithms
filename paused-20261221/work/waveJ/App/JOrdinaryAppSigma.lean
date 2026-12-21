import JOrdinaryAppPad
namespace Q484.Spectral
open scoped Classical
noncomputable section
variable {S J : Type} [Fintype S] [Fintype J]
variable (d : J → S → Type) [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ)

def repeatBlockTag (i : S) : (Σ k, d k i) ↪ J × (Σ k, d k i) where
  toFun := fun x => (x.1,x)
  inj' := fun _ _ h => congrArg Prod.snd h

theorem paddedBlocks_support (j : J) (x : ∀ i, Σ k, d k i) (i : S)
    (hi : (x i).1 ≠ j) : paddedBlocks d V j x = 0 := by
  unfold paddedBlocks contractSites
  apply Finset.sum_eq_zero
  intro y _
  have hne : sigmaLegEmbedding d j i (y i) ≠ x i :=
    fun h => hi (congrArg Sigma.fst h.symm)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [paddingMatrix,hne]),zero_mul]

theorem repeatBlockTag_eq :
    contractSites (fun i => paddingMatrix ℂ (repeatBlockTag d i)) (sigmaDirectTensor d V) =
      blockTensor (paddedBlocks d V) := by
  funext y
  unfold contractSites
  rw [Finset.sum_eq_single (fun i => (y i).2)]
  · simp only [sigmaDirectTensor,Finset.sum_apply,Finset.mul_sum,blockTensor]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : ∀ i, (y i).2.1 = j
    · by_cases h' : ∀ i, (y i).1 = j
      · have he (i : S) : repeatBlockTag d i (y i).2 = y i :=
          Prod.ext ((h i).trans (h' i).symm) rfl
        simp [paddingMatrix,he,h']
      · obtain ⟨i,hi⟩ := not_forall.mp h'
        have hn : repeatBlockTag d i (y i).2 ≠ y i :=
          fun hh => hi ((congrArg Prod.fst hh.symm).trans (h i))
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [paddingMatrix,hn]),zero_mul,
          if_neg h']
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [paddedBlocks_support d V j (fun i => (y i).2) i hi]
      simp
  · intro x _ hx
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext hx)
    have hn : repeatBlockTag d i (x i) ≠ y i := fun h => hi (congrArg Prod.snd h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [paddingMatrix,hn]),zero_mul]
  · simp

theorem OrdinarySystem.sigmaAdd (P : OrdinarySystem S) :
    P.value (fun i => Σ j, d j i) (sigmaDirectTensor d V) = ∑ j, P.value (d j) (V j) := by
  rw [← P.padValue (fun i => Σ j, d j i) (fun i => J × (Σ j, d j i))
    (repeatBlockTag d) (sigmaDirectTensor d V), repeatBlockTag_eq]
  exact paddedBlockValue d V P

#print axioms OrdinarySystem.sigmaAdd
end
end Q484.Spectral
