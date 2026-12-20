import Q484.MixedFull.TrueTowerCosts
namespace Q484.HeightGrid
open Q484.Mixed Q484.QuantTheta Q484.CompareFull
open scoped Classical

def zeroColumnFrequency (l m : ℕ) : BoundedFrequency l m :=
  ⟨fun _ => 0,by simp⟩

theorem chosenZeroColumn {F T : Type} [Field F] [Fintype T] [DecidableEq T]
    {n dim l : ℕ} (m : ℕ) (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Q484.Main.Letter (Fin n ⊕ T))
    (a : (Fin l → ℕ) → F) (y : Fin dim × T → Fˣ) :
    Q484.Mixed.jetConvolution a (torusJet y (pureColumnFreq e ιe (zeroColumnFrequency l m))
      (fun i => (pureColumnWeight e ιe (zeroColumnFrequency l m) i : F))) = a := by
  funext k
  rw [Q484.Mixed.jetConvolution,Finset.sum_eq_single_of_mem 0 (Finset.mem_Iic.mpr (fun t => Nat.zero_le (k t)))]
  · simp [torusJet,pureColumnWeight,pureColumnFreq,zeroColumnFrequency]
  intro i _ hi
  have hex : ∃ t, i t ≠ 0 := by
    by_contra! h
    exact hi (funext h)
  obtain ⟨t,ht⟩ := hex
  unfold torusJet
  have hz : (∏ j, ((pureColumnWeight e ιe (zeroColumnFrequency l m) j : F) ^ i j / ((i j).factorial : F))) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [pureColumnWeight,pureColumnFreq,zeroColumnFrequency,zero_pow ht])
  rw [hz]
  simp
#print axioms chosenZeroColumn
end Q484.HeightGrid

