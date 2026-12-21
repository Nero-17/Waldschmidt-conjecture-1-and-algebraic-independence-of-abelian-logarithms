import Q484.Crystal.ExceptionNeroGateFamily
import Q484.Crystal.ExceptionNeroGateBalanced
namespace Q484.Crystal
open scoped Classical
variable {I L H : Type} [Field L] [DecidableEq I]
set_option maxHeartbeats 1800000

noncomputable def neroGateFlatRead {N : ℕ} (word : Fin N → I × Fin 4)
    (Φ : (Fin N → Fin 2) → L) (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (a : Fin N → Fin 2) := ∑ u, Φ u * ∏ j, B (word j) (u j) (a j)

theorem exceptionNeroFlatTest {D : Type} [Fintype D] [DecidableEq D] {N : ℕ} {m : D → ℕ}
    (σ : (Σ a, Fin (m a)) ≃ Fin N) (p q : Fin 4 → L × L)
    (tag : ∀ a, Fin (m a) → Fin 4) (port : D → I) (G : H → I → NeroSL L)
    (v : (∀ a, NeroBalanced (m a)) → L) :
    let word := fun j => (port (σ.symm j).1, tag (σ.symm j).1 (σ.symm j).2)
    ∃ Φ : (Fin N → Fin 2) → L,
      (∀ u, Φ u ≠ 0 → ∀ i, (∑ j, if (word j).1 = i then
        (if u j = 0 then (1 : ℤ) else -1) else 0) = 0) ∧
      ∀ a, neroModeTest σ p q tag port (fun h i => (G h i).val) a v =
        fun h => neroGateFlatRead word Φ (fun l => neroModeMatrix p q l.2 * (G h l.1).val) a := by
  intro word
  let flat := fun (u : ∀ a, NeroBalanced (m a)) (j : Fin N) =>
    (u (σ.symm j).1).val (σ.symm j).2
  refine ⟨fun t => ∑ u, if flat u = t then v u else 0,?_,?_⟩
  · intro t ht i
    by_cases h : ∃ u, flat u = t
    · obtain ⟨u,rfl⟩ := h
      exact exceptionNeroGateBalanced σ port u i
    · exact (ht (Finset.sum_eq_zero fun u _ => if_neg fun he => h ⟨u,he⟩)).elim
  intro a
  funext h
  let B := fun l : I × Fin 4 => neroModeMatrix p q l.2 * (G h l.1).val
  change (∑ u : ∀ z, NeroBalanced (m z),
    (∏ z, ∏ j, B (port z, tag z j) ((u z).val j) (a (σ ⟨z,j⟩))) * v u) =
    ∑ t : Fin N → Fin 2, (∑ u, if flat u = t then v u else 0) *
      ∏ j, B (word j) (t j) (a j)
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _),mul_comm]
  congr 1
  rw [← Equiv.prod_comp σ (fun j => B (word j) (flat u j) (a j)), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun z _ => Finset.prod_congr rfl fun j _ => ?_
  let entry := fun x : Σ a, Fin (m a) =>
    B (port x.1, tag x.1 x.2) ((u x.1).val x.2) (a (σ ⟨z,j⟩))
  exact congrArg entry (σ.symm_apply_apply ⟨z,j⟩).symm

theorem exceptionNeroGateFlat [Fintype I] (d : I → ℕ) (p q : Fin 4 → L × L)
    (G : H → I → NeroSL L) (F₀ : (I → NeroSL L) → L)
    (f : H → L) (hf : f ∈ neroGateFamily d p q G F₀) :
    ∃ (word : Fin (∑ i, 4*d i) → I × Fin 4) (Φ : (Fin (∑ i, 4*d i) → Fin 2) → L),
      (∀ i, Fintype.card {j // (word j).1 = i} = 4*d i) ∧
      (∀ u, Φ u ≠ 0 → ∀ i, (∑ j, if (word j).1 = i then
        (if u j = 0 then (1 : ℤ) else -1) else 0) = 0) ∧
      (∀ a, (fun h => neroGateFlatRead word Φ (fun l => neroModeMatrix p q l.2 * (G h l.1).val) a)
        ∈ Submodule.span L (Set.range fun z : ↥(neroGateSpan (fun i => 3*d i) F₀) =>
          fun h => z.val (G h))) ∧
      ∃ a, f = fun h => neroGateFlatRead word Φ (fun l => neroModeMatrix p q l.2 * (G h l.1).val) a := by
  obtain ⟨h,r,e,b,count,tail,σ,v,hv,a,ha⟩ := hf
  let port : NeroJointParts h r ⊕ NeroJointPairs b → I := Sum.elim Sigma.fst Sigma.fst
  let tag := neroPadTag (m:=neroJointSizes h r e)
    (fun z => neroActiveTag (e z.1) (tail z.1) z.2) (fun _ : NeroJointPairs b => 0)
  obtain ⟨Φ,bal,eq⟩ := exceptionNeroFlatTest (m:=neroPadSize (neroJointSizes h r e))
    σ p q tag port G v
  refine ⟨fun j => (port (σ.symm j).1, tag (σ.symm j).1 (σ.symm j).2),Φ,?_,bal,
    fun j => (eq j) ▸ hv j,a,ha.trans (eq a)⟩
  obtain ⟨τ,hτ⟩ := exceptionNeroGateOrderSize d h r e b count
  intro i
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquiv (σ.symm.trans τ) ?_)) (hτ i)
  intro j
  simp [port]

#print axioms exceptionNeroGateFlat
end Q484.Crystal
