import Q484.Spectral.PlacedInstance
import JActualAppWeightedCost
import JActualAppChainExpense
import Q484.Spectral.PlacedMono
namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1800000
private theorem actualPlacedTwo29 {S I : Type} [Fintype S] [Fintype I] [Nonempty I]
    (Q : OrdinarySystem S) (p : I → S) :
    Q.placed p (fun i => i ∈ (Set.univ : Set I) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ 2 := by
  let D := fun i => i ∈ (Set.univ : Set I) → ZMod 2
  let E := incidenceBasis p D
  let M : ZMod 2 → ∀ s, Matrix (E s) Unit ℂ := fun a s x _ =>
    if ∀ i : {i // p i = s}, x i (Set.mem_univ _) = a then 1 else 0
  let V := fun a => contractSites (M a) (fun _ => (1 : ℂ))
  have hv (a : ZMod 2) : Q.value E (V a) ≤ 1 :=
    (Q.mono E (fun _ => Unit) (M a) (fun _ => 1)).trans_eq (Q.unit 1 one_ne_zero)
  have he : incidenceTensor p D (fullDiagonal Set.univ (ZMod 2)) = ∑ a, V a := by
    funext x
    rw [Finset.sum_apply]
    have val (a : ZMod 2) : V a x =
        if ∀ i : I, x (p i) ⟨i,rfl⟩ (Set.mem_univ i) = a then 1 else 0 := by
      simp only [V, contractSites, Fintype.sum_unique, mul_one]
      split
      · rename_i h
        apply Finset.prod_eq_one
        intro s _
        apply ite_eq_left
        rintro ⟨i,rfl⟩
        exact h i
      · rename_i h
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ (p i))
          (ite_eq_right (fun e => hi (e ⟨i,rfl⟩)))
    unfold incidenceTensor fullDiagonal
    split
    · rename_i h
      obtain ⟨a,ha⟩ := h
      rw [Finset.sum_eq_single a, val]
      · symm
        apply ite_eq_left
        intro i
        exact ha i (Set.mem_univ i)
      · intro b _ hb
        rw [val, ite_eq_right]
        intro h
        obtain ⟨i⟩ := ‹Nonempty I›
        exact hb ((h i).symm.trans (ha i (Set.mem_univ _)))
      · simp
    · rename_i h
      symm
      apply Finset.sum_eq_zero
      intro a _
      rw [val]
      apply ite_eq_right
      exact fun e => h ⟨a,fun i _ => e i⟩
  unfold OrdinarySystem.placed
  rw [he]
  refine (spectral_sum_le (d := E) V (Q.value E) (Q.value (fun i => ZMod 2 × E i))
    (Q.mono _ _) (Q.add E (ZMod 2))).trans ?_
  simpa [ZMod.card] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)

theorem actualNodeSelector29 {s : ℕ} (f : ProbeImage) (y : ExtendedSites s → ℝ × ℝ)
    (Q : OrdinarySystem (ExtendedSites s)) (a : ℝ) (hn : ProbeNormal f.cost y Q a) :
    f.cost (ChainSites s) (fun i => y (.inl i))
      (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ a := by
  let p := (Sum.inl : ChainSites s → ExtendedSites s)
  let D := fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2
  have h := actualPlacedTwo29 Q p
  rw [hn.placed p D _ (fullDiagonal_ne_zero _ _)]
  refine (mul_le_mul_of_nonneg_left ?_ hn.nonneg).trans_eq (mul_one a)
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).2
  rw [one_mul]
  rcases (Q.placedNonneg p D (fullDiagonal Set.univ (ZMod 2))).eq_or_lt with hz | hp
  · rw [← hz, log_zero]
    exact log_nonneg (by norm_num)
  · exact log_le_log hp h
#print axioms actualNodeSelector29
end Q484.Spectral
