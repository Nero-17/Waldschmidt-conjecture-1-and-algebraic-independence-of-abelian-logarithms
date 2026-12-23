import JActualAppChainLegs
import Q484.Spectral.ContractCompose
import Q484.Unnumbered20.NormalExtend

namespace Q484.Spectral
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def incidenceChainRead29 (s d t : ℕ) : ∀ i : ExtendedSites s,
    incidenceBasis Sum.inl (siteBasis s d t) i → extendedBasis s d t i
  | .inl j => fun x => x ⟨j,rfl⟩
  | .inr _ => fun _ => ()

def incidenceChainDelta29 (s d t : ℕ) (i : ExtendedSites s) :
    Matrix (incidenceBasis Sum.inl (siteBasis s d t) i) (extendedBasis s d t i) ℂ :=
  fun x y => if y = incidenceChainRead29 s d t i x then 1 else 0

private theorem readDeltaContract29 {S : Type} [Fintype S] {D E : S → Type}
    [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (read : ∀ i, D i → E i) (V : (∀ i, E i) → ℂ) :
    contractSites (fun i => (fun x y => if y = read i x then 1 else 0 :
      Matrix (D i) (E i) ℂ)) V = fun x => V (fun i => read i (x i)) := by
  let M : ∀ i, Matrix (D i) (E i) ℂ := fun i x y => if y = read i x then 1 else 0
  change contractSites M V = _
  funext x
  unfold contractSites
  rw [Finset.sum_eq_single (fun i => read i (x i))]
  · simp [M]
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show M i (x i) (y i) = 0 from if_neg hi), zero_mul]
  · simp

theorem incidenceChainReadback29 {s d t : ℕ} {N : ExtendedSites s → Type}
    [∀ i, Fintype (N i)] (V : SiteTensor s d t)
    (P : ∀ i, Matrix (extendedBasis s d t i) (N i) ℂ) (T : (∀ i, N i) → ℂ)
    (hp : extendTensor V = contractSites P T) :
    incidenceTensor (Sum.inl : ChainSites s → ExtendedSites s) (siteBasis s d t) V =
      contractSites (fun i => incidenceChainDelta29 s d t i * P i) T := by
  rw [← contractSites_comp, ← hp]
  exact (readDeltaContract29 (incidenceChainRead29 s d t) (extendTensor V)).symm

/-
Q484Recovery083 integration. At the declaration u29IncidenceChainReadback,
remove the sole outstanding parameter matrices082 after importing Q484Recovery082.
Replace the call matrices082 t hs M R L U A B hm below by its verified
actualChainMatrices29 equivalent on exactly those arguments and recheck.
The second equality supplies hZ for the mixed-alphabet actualChainContract29
step at each evaluation in Q484Recovery084 and U29_z. The first equality
retains the original extended network for the very same P.
-/
theorem u29IncidenceChainReadback
    (matrices082 : ∀ {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]
      [DecidableEq C] [DecidableEq H] (t : ℕ) (hs : 0 < s)
      (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
      (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
      (U : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ),
      (∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
        wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
        (if decide (w j.rev = 1) then A j else B j) u v) →
      ∃ P : ∀ i, Matrix (extendedBasis s d t i)
        (∀ k : Fin t × (Fin s ⊕ Bool), chainLegDim29 hs d C H k.2 i) ℂ,
        extendTensor (chainOutput M R L) = contractSites P
          (siteProduct (d := fun k : Fin t × (Fin s ⊕ Bool) => chainLegDim29 hs d C H k.2)
            (fun k => chainLegTensor29 hs U A B L k.2)))
    {s d : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]
    (t : ℕ) (hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (U : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (hm : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v) :
    let T := siteProduct (d := fun k : Fin t × (Fin s ⊕ Bool) => chainLegDim29 hs d C H k.2)
      (fun k => chainLegTensor29 hs U A B L k.2)
    ∃ P : ∀ i, Matrix (extendedBasis s d t i)
        (∀ k : Fin t × (Fin s ⊕ Bool), chainLegDim29 hs d C H k.2 i) ℂ,
      extendTensor (chainOutput M R L) = contractSites P T ∧
      incidenceTensor (Sum.inl : ChainSites s → ExtendedSites s) (siteBasis s d t)
        (chainOutput M R L) = contractSites (fun i => incidenceChainDelta29 s d t i * P i) T ∧
      (∀ x, incidenceTensor (Sum.inl : ChainSites s → ExtendedSites s) (siteBasis s d t)
        (chainOutput M R L) x = contractSites (fun i => incidenceChainDelta29 s d t i * P i) T x) ∧
      chainLegTensor29 hs U A B L (.inr true) =
        incidenceTensor (lastPlace hs) (lastDim C H (EndIndex s d))
          (contractSites (lastMaps L) lastWires) := by
  intro T
  obtain ⟨P,hP⟩ := matrices082 t hs M R L U A B hm
  have read := incidenceChainReadback29 (chainOutput (t := t) M R L) P T hP
  exact ⟨P,hP,read,congrFun read,rfl⟩

#print axioms incidenceChainReadback29
#print axioms u29IncidenceChainReadback
end
end Q484.Spectral
