import Q484.SignedFull.KatoLocal23
import Q484.SignedFull.KatoAdjacent23

namespace Q484.Signed

set_option maxHeartbeats 3200000 in
theorem katoLocalActual27 {G D : ℕ → Type*} {Δ M : Type*} [Group Δ] [Fintype Δ]
    [∀ n, Group (G n)] [∀ n, Group (D n)] [AddCommGroup M]
    [∀ n, DistribMulAction (G n) M] [∀ n, DistribMulAction (D n) M]
    [∀ n, TopologicalSpace (G n)] [∀ n, TopologicalSpace (D n)]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [∀ n, ContinuousSMul (G n) M]
    (π : ∀ n, G n →* Δ) (i : ∀ n, D n →* G n) (hi : ∀ n, Continuous (i n))
    (act : ∀ n x (m : M), i n x • m = x • m)
    (s : ∀ n, Δ → D n) (hs : ∀ n x, π n (i n (s n x)) = x)
    (t : ∀ n, Δ → G n) (ht : ∀ n x, π n (t n x) = x)
    (d : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
    (l : ∀ n, katoHOne22 (D (n+1)) M →+ katoHOne22 (D n) M)
    (v : ∀ n, katoHOne22 ((π (n+1)).comp (i (n+1))).ker M →+
      katoHOne22 ((π n).comp (i n)).ker M)
    (r : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
    (c : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (G n) M) d)
    (R : katoCompatible22 (A := fun n => katoHOne22 (D n) M) l →+ katoCompatible22 (A := fun n => katoHOne22 ((π n).comp (i n)).ker M) v)
    (C : katoCompatible22 (A := fun n => katoHOne22 ((π n).comp (i n)).ker M) v →+ katoCompatible22 (A := fun n => katoHOne22 (D n) M) l)
    (L : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (D n) M) l)
    (U : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 ((π n).comp (i n)).ker M) v)
    (cn : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (G n) M)
    (Cn : ∀ n, katoHOne22 ((π n).comp (i n)).ker M →+ katoHOne22 (D n) M)
    (hc : ∀ b n, (c b).val n = cn n (b.val n))
    (hC : ∀ b n, (C b).val n = Cn n (b.val n))
    (rep : ∀ n (b : katoHOne22 (π n).ker M) (f : (π n).ker → M), b.val = QuotientAddGroup.mk f →
      (cn n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) (t n) (ht n) f))
    (Rep : ∀ n (b : katoHOne22 ((π n).comp (i n)).ker M) (f : ((π n).comp (i n)).ker → M), b.val = QuotientAddGroup.mk f →
      (Cn n b).val = QuotientAddGroup.mk
        (katoTransfer22 ((π n).comp (i n)) (s n) (hs n) f))
    (hr : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d) (f : G n → M), (b.val n).val = QuotientAddGroup.mk f →
      ((r b).val n).val = QuotientAddGroup.mk (fun x : (π n).ker => f x))
    (hR : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (D n) M) l) (f : D n → M), (b.val n).val = QuotientAddGroup.mk f →
      ((R b).val n).val = QuotientAddGroup.mk (fun x : ((π n).comp (i n)).ker => f x))
    (hL : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d) (f : G n → M), (b.val n).val = QuotientAddGroup.mk f →
      ((L b).val n).val = QuotientAddGroup.mk (fun x => f (i n x)))
    (hU : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u) (f : (π n).ker → M), (b.val n).val = QuotientAddGroup.mk f →
      ((U b).val n).val = QuotientAddGroup.mk
        (fun x : ((π n).comp (i n)).ker => f ⟨i n x,x.property⟩)) :
    (∀ b, U (r b) = R (L b)) ∧ ∀ b, L (c b) = C (U b) := by
  constructor
  · intro b
    apply Subtype.ext
    funext n
    apply Subtype.ext
    obtain ⟨f,_,hf⟩ := (b.val n).property
    rw [hU n _ _ (hr n b f hf.symm), hR n _ _ (hL n b f hf.symm)]
    rfl
  intro b
  apply Subtype.ext
  funext n
  obtain ⟨rn,hrn⟩ := katoPull23 (M := M) (π n).ker.subtype continuous_subtype_val
    (fun _ _ => rfl)
  obtain ⟨Rn,hRn⟩ := katoPull23 (M := M) ((π n).comp (i n)).ker.subtype
    continuous_subtype_val (fun _ _ => rfl)
  have same (a : katoHOne22 (π n).ker M) (f : (π n).ker → M)
      (h : a.val = QuotientAddGroup.mk f) :
      (cn n a).val = QuotientAddGroup.mk
        (katoTransfer22 (π n) (fun x => i n (s n x)) (hs n) f) := by
    have hf : f ∈ signedCocycles (π n).ker M :=
      (signed_mk_mem_map_iff _ (signedCoboundary_le_cocycles (π n).ker M) f).mp
        (h ▸ a.property)
    rw [rep n a f h]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr
      (katoSection22 (π n) (fun x => i n (s n x)) (t n) (hs n) (ht n) f hf.2)
  obtain ⟨lo,up,hlo,hup,_,sq⟩ := katoLocal23 (π n) (i n) (hi n) (act n)
    (s n) (hs n) rn (cn n) Rn (Cn n) hrn same hRn (Rep n)
  have low (a : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d) : (L a).val n = lo (a.val n) := by
    obtain ⟨f,_,hf⟩ := (a.val n).property
    exact Subtype.ext ((hL n a f hf.symm).trans (hlo _ f hf.symm).symm)
  have high : (U b).val n = up (b.val n) := by
    obtain ⟨f,_,hf⟩ := (b.val n).property
    exact Subtype.ext ((hU n b f hf.symm).trans (hup _ f hf.symm).symm)
  rw [low, hc, sq, hC, high]

#print axioms katoLocalActual27
end Q484.Signed
