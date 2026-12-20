import Q484.HeightFull.ChosenGeneratorModelGrid
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Scales Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {I B : Type} [LinearOrder I] [Fintype I] [AddCommGroup B]
    {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "T" => I ⊕ (Fin 2 ⊕ Fin 2)

private def chosenSplitPair (a b : Fin d) (hab : a ≠ b) (N : ℕ) :
    Multiplicative (Fin d → ZMod N) ≃
      ({j : Fin d // j ≠ a ∧ j ≠ b} → ZMod N) × (ZMod N × ZMod N) where
  toFun x := (fun j => x.toAdd j.val, x.toAdd a,x.toAdd b)
  invFun y := Multiplicative.ofAdd fun j =>
    if ha : j = a then y.2.1 else if hb : j = b then y.2.2 else y.1 ⟨j, ha, hb⟩
  left_inv x := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd x.toAdd
    apply congrArg Multiplicative.ofAdd
    funext j
    by_cases h : j = a
    · subst j; simp
    by_cases k : j = b
    · subst j; simp [h]
    simp [h,k]
  right_inv y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j; simp [j.property.1,j.property.2]
    · simp
    · simp [hab.symm]

theorem chosenDeletePair (π : Equiv.Perm G) (a b : Fin d) (hab : a ≠ b) :
    ∃ s : Finset G, s.card * N^2 = Fintype.card G ∧
    ∀ x ∉ s, ((π x).toAdd a,(π x).toAdd b) ≠ (0,0) := by
  let f := π.trans (chosenSplitPair a b hab N)
  let s := (Finset.univ : Finset ({j : Fin d // j ≠ a ∧ j ≠ b} → ZMod N)) ×ˢ ({(0,0)} : Finset (ZMod N × ZMod N))
  refine ⟨s.map f.symm.toEmbedding,?_,?_⟩
  · rw [Finset.card_map,Fintype.card_congr f]
    simp only [s,Finset.card_product,Finset.card_univ,Finset.card_singleton,mul_one,
      Fintype.card_prod,ZMod.card,pow_two]
  · intro x hx h
    apply hx
    refine Finset.mem_map.mpr ⟨f x,?_,f.symm_apply_apply x⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_singleton.mpr h⟩

variable (e : Fin d ≃ Col I (PairIndex I)) (β : killedBy N B ≃+ ZMod N × ZMod N)

theorem chosenGeneratorDelete (π : Equiv.Perm G) (s : Finset T) :
    ∃ chart : Finset G, chart.card * N^2 ≤ s.card * Fintype.card G ∧
    ∀ x ∉ chart, ∀ i ∈ s, chosenGeneratorBase β ((π x).toAdd ∘ e.symm) i ≠ 0 := by
  have h (i : T) : e.symm (chosenAxis i 0) ≠ e.symm (chosenAxis i 1) := by
    apply e.symm.injective.ne
    rcases i with i|i|i <;> simp [chosenAxis]
  choose t ht hx using fun i => chosenDeletePair π _ _ (h i)
  refine ⟨s.biUnion t,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    simp only [ht,Finset.sum_const,smul_eq_mul,le_refl]
  · intro x hn i hi hz
    apply hx i x (fun hm => hn (Finset.mem_biUnion.mpr ⟨i,hi,hm⟩))
    have hu (v : ZMod N × ZMod N) (hv : (β.symm v).val = 0) : v = 0 := by
      apply β.symm.injective
      rw [map_zero]
      exact Subtype.ext hv
    let w := (π x).toAdd ∘ e.symm
    rcases i with i|i|i
    · have hv := hu (-w (.log i 0),-w (.log i 1)) hz
      have hm : -(w (.log i 0),w (.log i 1)) = (0 : ZMod N × ZMod N) := hv
      exact neg_eq_zero.mp hm
    · exact hu (w (.moving 0 i),w (.moving 1 i)) hz
    · exact hu (w (.fixed 0 i),w (.fixed 1 i)) hz
#print axioms chosenGeneratorDelete
end
end Q484.HeightGrid
